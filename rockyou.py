#!/usr/bin/env python3
"""
Rockyou — Roku free live-TV playlist + EPG generator (from Matt Huisman's feed).

Source : https://github.com/matthuisman/i.mjh.nz  Roku/.channels.json.gz
Streams: https://jmp2.uk/rok-<id>.m3u8   (Matt's resolver mints the real stream)

Why this exists: the channels JSON is a per-scrape SNAPSHOT. When Roku hands
Matt a partial lineup on a given run, channels vanish from that snapshot and
reappear days/weeks later (e.g. "Stingray Hooked" gone 9/23, still live on Roku).
A playlist built straight from one snapshot inherits those gaps.

Fix: a ROLLING MERGE. We keep a state file of every channel ever seen with a
last-seen date, and carry a channel through transient absences until it has
been gone for GRACE_DAYS. So the guide stops losing channels.

Outputs (committed to the repo, read by TiviMate):
  roku.m3u          flat playlist, jmp2.uk stream URLs, consolidated groups
  roku_epg.xml      XMLTV built from each channel's `programs`
  rockyou_state.json.gz   rolling state (do not delete)
  roku_years.json.gz      movie-year cache from Roku's own content API (safe to delete; refills)
"""

import re
import sys
import gzip
from concurrent.futures import ThreadPoolExecutor
import json
import time
import collections
import requests
import xml.etree.ElementTree as ET
from io import BytesIO
from datetime import datetime, timezone

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

SOURCE_URL = "https://github.com/matthuisman/i.mjh.nz/raw/refs/heads/master/Roku/.channels.json.gz"
STREAM_TMPL = "https://jmp2.uk/rok-{id}.m3u8"

# Matt's rich Roku EPG (title, description, episode-num, per-programme art).
# We enrich our guide from this and strip the redundant sub-title (Roku always
# repeats the title as the episode title). Falls back to a titles-only guide
# built from the channels JSON if this fetch fails.
MATT_EPG_URL = "https://github.com/matthuisman/i.mjh.nz/raw/refs/heads/master/Roku/all.xml.gz"

# Point this at YOUR repo's raw path so TiviMate pulls the EPG we generate.
EPG_RAW_URL = "https://raw.githubusercontent.com/s-digweed/Rockyou/main/roku_epg.xml.gz"

STATE_FILE = "rockyou_state.json.gz"
YEARS_FILE = "roku_years.json.gz"

# Movie years: Matt's EPG has none, but every programme's icon URL carries its Roku
# content id, and Roku's public content API returns type + releaseYear for it (no key).
ROKU_CONTENT_URL = ("https://therokuchannel.roku.com/api/v2/homescreen/content/"
                    "https%3A%2F%2Fcontent.sr.roku.com%2Fcontent%2Fv1%2Froku-trc%2F{id}")
YEARS_NEW_PER_RUN = 4000     # new ids looked up per run (enough for every Roku movie in one go)
YEARS_RECHECK_DAYS = 1       # ids Roku had no year for are asked again next day
M3U_FILE   = "roku.m3u"
EPG_FILE   = "roku_epg.xml.gz"

# Keep a channel that has dropped out of the feed this long after it was last
# seen, then let it go as genuinely dead. 50 days rides out even Roku's
# month-long benching of a channel before treating it as truly removed.
GRACE_DAYS = 50

# Default duration for a channel's LAST programme (Roku blocks are ~4h).
LAST_PROG_SECONDS = 4 * 3600

UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
REQ_TIMEOUT = 30

# Consolidate Roku's ~90 granular genre tags into a tidy set of groups.
# (Ported from the Buddy generator so groups match what you already use.)
GROUP_MAP = {
    # -> Auto & Motorsports
    "Auto": "Auto & Motorsports",
    "Auto Racing": "Auto & Motorsports",
    # -> Comedy
    "Romantic Comedy": "Comedy",
    # -> Documentary
    "Nature": "Documentary",
    # -> Faith & Family
    "Faith": "Faith & Family",
    "Family": "Faith & Family",
    "Religious": "Faith & Family",
    # -> Gaming & Tech
    "Computers": "Gaming & Tech",
    "Esports": "Gaming & Tech",
    "Gaming": "Gaming & Tech",
    # -> Health
    "Medical": "Health",
    # -> Movies
    "Adventure": "Movies",
    "Fantasy": "Movies",
    "Horror": "Movies",
    "Science Fiction": "Movies",
    "Suspense": "Movies",
    "Thriller": "Movies",
    # -> News
    "Newsmagazine": "News",
    "Politics": "News",
    "Special": "News",
    # -> Sports
    "Action": "Sports",
    "Action Sports": "Sports",
    "Baseball": "Sports",
    "Basketball": "Sports",
    "Bicycle": "Sports",
    "Billiards": "Sports",
    "Bmx Racing": "Sports",
    "Boat Racing": "Sports",
    "Boxing": "Sports",
    "Bullfighting": "Sports",
    "Cycling": "Sports",
    "Drag Racing": "Sports",
    "Fishing": "Sports",
    "Football": "Sports",
    "Golf": "Sports",
    "Hockey": "Sports",
    "Hunting": "Sports",
    "Judo": "Sports",
    "Karate": "Sports",
    "Martial Arts": "Sports",
    "Mixed Martial Arts": "Sports",
    "Motorcycle": "Sports",
    "Motorcycle Racing": "Sports",
    "Motorsports": "Sports",
    "Olympics": "Sports",
    "Outdoors": "Sports",
    "Rodeo": "Sports",
    "Rugby": "Sports",
    "Skateboarding": "Sports",
    "Snowboarding": "Sports",
    "Soccer": "Sports",
    "Sports Talk": "Sports",
    "Surfing": "Sports",
    "Tennis": "Sports",
    "Volleyball": "Sports",
    "Western": "Sports",
    "Wrestling": "Sports",
    # -> TV & Entertainment
    "Comedy Drama": "TV & Entertainment",
    "Drama": "TV & Entertainment",
    "Entertainment": "TV & Entertainment",
    "History": "TV & Entertainment",
    "Reality": "TV & Entertainment",
    "Sitcom": "TV & Entertainment",
    "Soap": "TV & Entertainment",
    "Talk": "TV & Entertainment",
}

# Per-channel group overrides, keyed by Roku channel id (stable across renames).
# These win over GROUP_MAP, and are how we retire one-channel categories by
# moving their sole member elsewhere.
CHANNEL_OVERRIDES = {
    "98cafb7f4b01848a967fda4bd2225bd7": "Sports",           # Unbeaten Sports (was 3X3 Basketball)
    "3b1bd759566ea4c0fe9d7d6eb354d23d": "Sports",           # Triton Poker (was Card Games)
    "ac0caef9123a35df3b884b139340a597": "Sports",           # CW Presents WWE NXT (was Pro Wrestling)
    "9aff620ece2457a3a7572886ecae0495": "Music",            # Super Simple Songs (was Children-Music)
    "ada4254a1dd65c138f62e7c45affb45c": "Home Improvement", # GARDEN with Monty Don (was House/Garden)
    "7e9fe2b4c7ba5869af6d60adbf4b7c86": "Home Improvement", # This Old House (was Educational)
    "c7825e03df4a5bf4bdc87d65b7e3cdbb": "Home Improvement", # This Old House Classic (was Educational)
    "ccfcc3307fa908684a95bf9643b1b935": "Home Improvement", # This Old House Shorts (was Educational)
    "4d62b7d4fc91fbc2b528eb10857d7ab8": "Documentary",      # Space Live (was Educational)
    "0141916713c53d074650f14e2c9ff61e": "Crime",            # Britbox Mysteries (was Crime Drama)
    "586bd3d19f6e4b7a5cf3458722984b82": "Entertainment",    # Court TV Legendary Trials (was Law)
    "091bf303c7fd2bc2ec6683b1dbbadae1": "Entertainment",    # Storage Wars by A&E (was Auction)
}

# Final display-name rename applied to every group (catches both mapped genres
# and groups carried in on seeded/retained channels).
GROUP_RENAME = {
    "TV & Entertainment": "Entertainment",
}


def now_ts():
    return int(datetime.now(timezone.utc).timestamp())


def fetch_channels():
    """Download and parse Matt's Roku channels JSON (gzipped)."""
    r = requests.get(SOURCE_URL, headers={"User-Agent": UA}, timeout=REQ_TIMEOUT)
    r.raise_for_status()
    raw = gzip.decompress(r.content)
    data = json.loads(raw)
    chans = data.get("channels", {})
    if not chans:
        raise RuntimeError("source returned no channels")
    return chans


# ---------------------------------------------------------------------------
# Rolling merge — the disappearing-channel fix
# ---------------------------------------------------------------------------

def load_state():
    try:
        with gzip.open(STATE_FILE, "rt", encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        print("No prior state (first run).")
        return {}
    except Exception as e:
        print(f"State load warning: {e}")
        return {}


def save_state(state):
    try:
        with gzip.open(STATE_FILE, "wt", encoding="utf-8") as f:
            json.dump(state, f)
    except Exception as e:
        print(f"State save warning: {e}")


def merge(current, state):
    """Union this run's channels with retained state.

    current: {id: channel dict from the feed}
    state:   {id: channel dict + 'last_seen' + 'missing_runs'} from prior runs
    Returns (merged {id: channel}, stats).
    """
    now = now_ts()
    grace = GRACE_DAYS * 86400
    merged = {}
    seen_now = set(current)

    # 1) everything in this run: refresh data, stamp last_seen
    for cid, ch in current.items():
        rec = dict(ch)
        rec["last_seen"] = now
        rec["missing_runs"] = 0
        merged[cid] = rec

    # 2) channels only in prior state: keep within the grace window
    retained, dropped = [], []
    for cid, ch in state.items():
        if cid in seen_now:
            continue
        last = ch.get("last_seen", 0)
        if now - last <= grace:
            rec = dict(ch)
            rec["missing_runs"] = ch.get("missing_runs", 0) + 1
            merged[cid] = rec                    # carry it forward
            retained.append((ch.get("name", cid), int((now - last) / 86400)))
        else:
            dropped.append((ch.get("name", cid), int((now - last) / 86400)))

    stats = {
        "in_feed": len(current),
        "retained": retained,
        "dropped": dropped,
        "total": len(merged),
    }
    return merged, stats


# ---------------------------------------------------------------------------
# Output builders
# ---------------------------------------------------------------------------

def group_of(ch, cid=None):
    if cid and cid in CHANNEL_OVERRIDES:
        g = CHANNEL_OVERRIDES[cid]
    else:
        raw = (ch.get("groups") or ["Other"])[0] if ch.get("groups") else "Other"
        g = GROUP_MAP.get(raw, raw)
    return GROUP_RENAME.get(g, g)


def m3u_escape(s):
    return str(s).replace('"', "'").replace("\n", " ").strip()


def build_m3u(merged):
    lines = [f'#EXTM3U url-tvg="{EPG_RAW_URL}"']
    # group, then name — matches the ordering you already have
    ordered = sorted(
        merged.items(),
        key=lambda kv: (group_of(kv[1], kv[0]).lower(), (kv[1].get("name") or "").lower()),
    )
    for cid, ch in ordered:
        name = m3u_escape(ch.get("name") or cid)
        chno = ch.get("chno")
        chno = str(chno) if chno is not None and str(chno).isdigit() else ""
        logo = ch.get("logo") or ""
        grp = m3u_escape(group_of(ch, cid))
        lines.append(
            f'#EXTINF:-1 channel-id="{cid}" tvg-id="{cid}" tvg-chno="{chno}" '
            f'tvg-name="{name}" tvg-logo="{logo}" group-title="{grp}",{name}'
        )
        lines.append(STREAM_TMPL.format(id=cid))
    return "\n".join(lines) + "\n"


def xml_escape(s):
    return (str(s).replace("&", "&amp;").replace("<", "&lt;")
            .replace(">", "&gt;").replace('"', "&quot;"))


def xt(ts):
    return datetime.fromtimestamp(int(ts), tz=timezone.utc).strftime("%Y%m%d%H%M%S +0000")


def _epg_ts(s):
    try:
        return int(datetime.strptime(s.split()[0], "%Y%m%d%H%M%S")
                   .replace(tzinfo=timezone.utc).timestamp())
    except Exception:
        return None


def load_years():
    try:
        with gzip.open(YEARS_FILE, "rt", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_years(cache):
    with gzip.open(YEARS_FILE, "wt", encoding="utf-8") as f:
        json.dump(cache, f, separators=(",", ":"), sort_keys=True)


def _roku_meta(cid):
    """-> [type, year] from Roku's content API, or ["", 0] if it can't say."""
    for attempt in range(3):                         # Roku rate-limits bursts: back off and retry
        try:
            r = requests.get(ROKU_CONTENT_URL.format(id=cid), headers={"User-Agent": UA}, timeout=15)
        except Exception:
            r = None
        if r is not None and r.status_code == 200:
            break
        time.sleep(2 * (attempt + 1))
    else:
        return None                                   # failed: not cached, tried again next run
    try:
        j = r.json()
        y = j.get("releaseYear") or (j.get("releaseDate") or "")[:4]
        return [j.get("type") or "", int(y) if str(y).isdigit() else 0]
    except Exception:
        return ["", 0]


_CID = re.compile(r"/id/([0-9a-f]{32})/")
_SE = re.compile(r"^(S\d+)\s*(E\d+)", re.I)
_HAS_YEAR = re.compile(r"\((?:19|20)\d\d\)\s*$")


def add_movie_years(progs, cache):
    """Append " (YYYY)" to movie and TV-special titles (programmes with no episode-num), using Roku's own
    release year. Looks up at most YEARS_NEW_PER_RUN new ids per run; cached after that."""
    now = now_ts()
    want = {}
    for p in progs:
        if p.find("episode-num") is not None:
            continue
        ic = p.find("icon")
        m = _CID.search(ic.get("src", "")) if ic is not None else None
        if m:
            want.setdefault(m.group(1), []).append(p)
    todo = [c for c in want
            if c not in cache or (not cache[c][1] and now - cache[c][2] > YEARS_RECHECK_DAYS * 86400)]
    todo = todo[:YEARS_NEW_PER_RUN]
    if todo:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for c, meta in zip(todo, ex.map(_roku_meta, todo)):
                if meta is not None:                  # only real answers are cached
                    cache[c] = meta + [now]
    added = 0
    for c, ps in want.items():
        kind, year = (cache.get(c) or ["", 0])[:2]
        if kind not in ("movie", "tvspecial") or not year:
            continue
        for p in ps:
            t = p.find("title")
            if t is not None and t.text and not _HAS_YEAR.search(t.text):
                t.text = f"{t.text.strip()} ({year})"
                added += 1
    left = sum(1 for c in want if c not in cache)
    print(f"Movie years: {added} titles dated, {len(todo)} looked up this run"
          + (f", {left} still to look up" if left else ""))


def build_epg_rich(merged):
    """Enrich the guide from Matt's rich Roku EPG (all.xml.gz): keep title,
    description, episode-num and programme art, but DROP <sub-title> whenever it
    just repeats <title> (Roku always does this). Filtered to our channels and
    pruned to future programmes. Returns the XMLTV string, or None on failure."""
    try:
        r = requests.get(MATT_EPG_URL, headers={"User-Agent": UA}, timeout=REQ_TIMEOUT)
        r.raise_for_status()
        root = ET.parse(BytesIO(gzip.decompress(r.content))).getroot()
    except Exception as e:
        print(f"Rich EPG fetch/parse failed ({e}); falling back to titles-only guide")
        return None

    keep = set(merged)
    now = now_ts()
    out = ['<?xml version="1.0" encoding="UTF-8"?>', "<tv>"]
    kept_ch = kept_prog = deduped = 0

    for ch in root.findall("channel"):
        if ch.get("id") in keep:
            out.append(ET.tostring(ch, encoding="unicode").strip())
            kept_ch += 1

    progs = []
    for p in root.findall("programme"):
        if p.get("channel") not in keep:
            continue
        stop = _epg_ts(p.get("stop", ""))
        if stop is not None and stop <= now:
            continue                                  # drop finished programmes
        progs.append(p)

    try:
        years = load_years()
        add_movie_years(progs, years)
        save_years(years)
    except Exception as e:                            # years are a nicety; never block the guide
        print(f"Movie years skipped: {e}")

    for p in progs:
        title = (p.findtext("title") or "").strip()
        st = p.find("sub-title")
        if st is not None and (st.text or "").strip() == title:
            p.remove(st)                              # <-- the fix: drop the repeat
            deduped += 1
        for en in p.findall("episode-num"):           # house style: "S04 E09", not "S04E09"
            if en.get("system") == "onscreen" and en.text:
                en.text = _SE.sub(r"\1 \2", en.text.strip())
        out.append(ET.tostring(p, encoding="unicode").strip())
        kept_prog += 1

    out.append("</tv>")
    print(f"Rich EPG: {kept_ch} channels, {kept_prog} future programmes, "
          f"{deduped} repeated sub-titles removed")
    return "\n".join(out) + "\n"


def build_epg_thin(merged):
    """Fallback: titles-only guide built from the channels JSON `programs`
    (used only if Matt's rich EPG can't be fetched)."""
    now = now_ts()
    out = ['<?xml version="1.0" encoding="UTF-8"?>', "<tv>"]
    for cid, ch in merged.items():
        name = xml_escape(ch.get("name") or cid)
        logo = ch.get("logo") or ""
        el = f'<channel id="{cid}"><display-name>{name}</display-name>'
        if logo:
            el += f'<icon src="{xml_escape(logo)}" />'
        el += "</channel>"
        out.append(el)
    for cid, ch in merged.items():
        progs = sorted(ch.get("programs") or [], key=lambda p: p[0])
        for i, p in enumerate(progs):
            start = int(p[0])
            title = p[1] if len(p) > 1 else (ch.get("name") or "")
            stop = int(progs[i + 1][0]) if i + 1 < len(progs) else start + LAST_PROG_SECONDS
            if stop <= now:
                continue
            out.append(
                f'<programme start="{xt(start)}" stop="{xt(stop)}" channel="{cid}">'
                f"<title>{xml_escape(title)}</title></programme>"
            )
    out.append("</tv>")
    return "\n".join(out) + "\n"


def build_epg(merged):
    """Prefer Matt's rich, de-duped EPG; fall back to titles-only."""
    return build_epg_rich(merged) or build_epg_thin(merged)


# ---------------------------------------------------------------------------
# Status page (status.json for PlexTV's status.html, Roku tab)
# ---------------------------------------------------------------------------

def write_status(merged, stats, n_prog):
    """Every channel (US only), whether it's in Roku's feed right now or being
    kept through a gap, plus playlist/guide freshness for the Health tab."""
    try:
        from status_page import update_status, epg_stats
    except ImportError:
        print("status_page.py missing - status page skipped"); return
    now = now_ts()
    rows = []
    for cid, ch in merged.items():
        missing = ch.get("missing_runs", 0) > 0
        days = int((now - ch.get("last_seen", now)) / 86400)
        rows.append({
            "id": cid, "name": ch.get("name") or cid, "logo": ch.get("logo") or "",
            "group": group_of(ch, cid),
            "status": "kept" if missing else "free",
            "detail": (f"Off Roku's feed {days}d, kept until day {GRACE_DAYS}" if days
                       else "Off Roku's feed today, kept") if missing else "",
        })
    iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    notes = [
        "No VPN needed: streams play through jmp2.uk",
        f"{stats['in_feed']:,} channels in Roku's feed this run; "
        f"{len(stats['retained']):,} kept through gaps (held {GRACE_DAYS} days after they drop)",
        f"Guide holds {n_prog:,} programmes",
    ]
    if stats["dropped"]:
        notes.append(f"{len(stats['dropped'])} dropped this run after {GRACE_DAYS} days off the feed")
    health = {"repo": "s-digweed/Rockyou", "every_h": 3,
              "m3u_updated": iso, "epg_updated": iso, "notes": notes}
    health.update(epg_stats(EPG_FILE))
    update_status("Roku (Rockyou)", {"us": {"name": "United States", "channels": rows}},
                  "status.json", "status_state.json", health=health)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def run(state_in=None, current_override=None):
    """Core pipeline. Params let tests inject data; production uses neither."""
    current = current_override if current_override is not None else fetch_channels()
    print(f"Feed: {len(current)} channels")

    state = state_in if state_in is not None else load_state()
    merged, stats = merge(current, state)

    print(f"Retained through gaps: {len(stats['retained'])}")
    for name, days in sorted(stats["retained"], key=lambda x: -x[1])[:25]:
        print(f"  + kept {name}  (missing {days}d)")
    if stats["dropped"]:
        print(f"Dropped (dead > {GRACE_DAYS}d): {len(stats['dropped'])}")
        for name, days in stats["dropped"]:
            print(f"  - dropped {name}  (missing {days}d)")

    m3u = build_m3u(merged)
    epg = build_epg(merged)

    with open(M3U_FILE, "w", encoding="utf-8") as f:
        f.write(m3u)
    with gzip.open(EPG_FILE, "wt", encoding="utf-8") as f:   # gzipped EPG (TiviMate reads it natively)
        f.write(epg)
    save_state(merged)

    n_prog = epg.count("<programme ")
    print(f"Wrote {M3U_FILE} ({len(merged)} channels) and {EPG_FILE} ({n_prog} programmes)")
    try:
        write_status(merged, stats, n_prog)
    except Exception as e:                       # the playlist matters more than the status page
        print(f"status page skipped: {e}")
    return merged, stats


def main():
    try:
        run()
    except Exception as e:
        print(f"ERROR: {e}")
        print("Leaving previous files untouched.")
        sys.exit(1)


if __name__ == "__main__":
    main()

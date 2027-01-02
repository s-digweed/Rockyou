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

Extras (roku_streams.py): every other free live channel on The Roku Channel (~570),
with links made by Roku itself on each run. They're DRM-protected but TiviMate unlocks them
(Widevine) with a US VPN, so the playlist names them "Name (Geoblocked)" (the guide keeps the
plain name) and files them under their real genre, taken from their own guide listings.

Outputs (committed to the repo, read by TiviMate):
  roku.m3u          flat playlist: jmp2.uk links for Matt's channels, Roku's own links for the extras
  roku_epg.xml      XMLTV built from each channel's `programs`
  rockyou_state.json.gz   rolling state (do not delete)
  roku_years.json.gz      movie-year cache from Roku's own content API (safe to delete; refills)
  roku_playids.json.gz    play-id cache for the extras (safe to delete; refills)
  roku_meta.json.gz       TMDB/OMDb cache: episode names, descriptions, film years (safe to delete; refills)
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

# Matt's rich Roku EPG: second choice after our own Roku fetch (roku_guide.py), used for
# channels Roku itself gave no listings for, and to top up the end of shorter ones.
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
        if ch.get("extra") and "(Geoblocked)" not in name:
            name += " (Geoblocked)"
        chno = ch.get("chno")
        chno = str(chno) if chno is not None and str(chno).isdigit() else ""
        logo = ch.get("logo") or ""
        grp = m3u_escape(group_of(ch, cid))
        lines.append(
            f'#EXTINF:-1 channel-id="{cid}" tvg-id="{cid}" tvg-chno="{chno}" '
            f'tvg-name="{name}" tvg-logo="{logo}" group-title="{grp}",{name}'
        )
        if ch.get("dash"):                       # Widevine DASH: TiviMate reads these lines
            lines.append("#KODIPROP:inputstream.adaptive.manifest_type=mpd")
            lines.append("#KODIPROP:inputstream.adaptive.license_type=com.widevine.alpha")
            if ch.get("lic"):
                lines.append(f"#KODIPROP:inputstream.adaptive.license_key={ch['lic']}")
        lines.append(ch.get("url") or STREAM_TMPL.format(id=cid))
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
# Sub-titles that are only an episode number ("Episode 12", "Show EP 4", "Season 2 Episode 5"):
# pointless next to the S/E badge, so they go when there IS an S/E.
_EPW = (r"(?:episodes?|episodios?|épisodes?|episódios?|avsnitt|afsnit|folge|aflevering|jakso|odcinek"
        r"|cap[ií]tulos?|kapitel|eps?\.?)")
_SEASONW = r"(?:season|saison|temporada|serie|staffel|stagione|säsong|sæson|sesong|kausi)"
_EPNUM_SUB = re.compile(
    rf"^\s*(?:(?P<show>.+?)\s*[:\-–—]?\s+)??(?:{_SEASONW}\s*\d+\s*[,:\-]?\s*)?{_EPW}\s*:?\s*#?\s*\d+\s*$",
    re.I)


_NUM_WORDS = ("one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve|thirteen|fourteen"
              "|fifteen|sixteen|seventeen|eighteen|nineteen|twenty")
_PLACEHOLDER_SUB = re.compile(rf"^\s*(?:episode|part|chapter|ep\.?)\s*(?:\d+|{_NUM_WORDS})\s*$", re.I)


_EP_ONLY_SUB = re.compile(rf"^\s*(?:episode|ep\.?)\s*(\d+|{_NUM_WORDS})\s*$", re.I)
_NUM_WORD_VALUE = {w: i for i, w in enumerate(_NUM_WORDS.split("|"), 1)}


def _num(x):
    return int(x) if x.isdigit() else _NUM_WORD_VALUE.get(x.lower(), 0)


def _words(s):
    """Lower-case words only: punctuation and spacing ignored (for "inside the title")."""
    import unicodedata
    s = unicodedata.normalize("NFKC", s or "").lower()
    return " ".join(re.findall(r"[^\W_]+", s))


def add_movie_years(progs, cache, enricher=None, movie_channels=frozenset()):
    """Append " (YYYY)" to movie and TV-special titles (programmes with no episode-num), using Roku's own
    release year. Looks up at most YEARS_NEW_PER_RUN new ids per run; cached after that."""
    now = now_ts()
    want = {}
    for p in progs:
        if p.find("episode-num") is not None:
            continue
        cid = p.get("roku_cid")
        if not cid:
            ic = p.find("icon")
            m = _CID.search(ic.get("src", "")) if ic is not None else None
            cid = m.group(1) if m else None
        if cid:
            want.setdefault(cid, []).append(p)
    todo = [c for c in want
            if c not in cache or (not cache[c][1] and now - cache[c][2] > YEARS_RECHECK_DAYS * 86400)]
    todo = todo[:YEARS_NEW_PER_RUN]
    if todo:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for c, meta in zip(todo, ex.map(_roku_meta, todo)):
                if meta is not None:                  # only real answers are cached
                    cache[c] = meta + [now]
    added = fallback = 0
    for c, ps in want.items():
        kind, year = (cache.get(c) or ["", 0])[:2]
        # Films only: Roku labels many news/talk/live slots "tvspecial" ("24 horas", "The Matt Gaetz Show"),
        # and a few of its years are typos in the future ("Getting Even with Dad (2094)").
        if year > datetime.now(timezone.utc).year:
            year = 0
        if not year and enricher and (kind == "movie" or (c in cache and not kind
                                                          and ps[0].get("channel") in movie_channels)):
            # Roku has no year: TMDB, then OMDb - exact title match with one clear answer only
            t0 = (ps[0].findtext("title") or "").strip()
            year = enricher.movie_year(t0) if t0 and not _HAS_YEAR.search(t0) else 0
            if year:
                kind = "movie"; fallback += 1
        if kind != "movie" or not year:
            continue
        for p in ps:
            t = p.find("title")
            if t is not None and t.text and not _HAS_YEAR.search(t.text):
                t.text = f"{t.text.strip()} ({year})"
                added += 1
    left = sum(1 for c in want if c not in cache)
    print(f"Movie years: {added} titles dated ({fallback} films dated via TMDB/OMDb), {len(todo)} looked up this run"
          + (f", {left} still to look up" if left else ""))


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


_NS_FROM_ON = re.compile(r"^\s*(?:S(\d+))?\s*(?:E(\d+))?\s*$", re.I)


def add_xmltv_ns(p):
    """Give a programme with only an onscreen number its xmltv_ns too ("S01 E05" -> "0.4.",
    "S03" -> "2..", "E12" -> ".11."; season 0 counts as episode-only). Returns 1 if added."""
    ens = p.findall("episode-num")
    if not ens or any(en.get("system") == "xmltv_ns" for en in ens):
        return 0
    on = next((en for en in ens if en.get("system") == "onscreen" and en.text), None)
    m = _NS_FROM_ON.match(on.text) if on is not None else None
    if not m or not (m.group(1) or m.group(2)):
        return 0
    s, e = (int(m.group(1)) if m.group(1) else 0), (int(m.group(2)) if m.group(2) else 0)
    if s >= 1 and e >= 1:
        ns = f"{s - 1}.{e - 1}."
    elif s >= 1:
        ns = f"{s - 1}.."
    elif e >= 1:
        ns = f".{e - 1}."
    else:
        return 0
    el = ET.Element("episode-num", {"system": "xmltv_ns"})
    el.text = ns
    p.insert(list(p).index(on), el)
    return 1


def _matt_programmes(merged):
    """Matt's rich guide, as {channel: [future <programme> elements]} ({} if unavailable)."""
    try:
        r = requests.get(MATT_EPG_URL, headers={"User-Agent": UA}, timeout=REQ_TIMEOUT)
        r.raise_for_status()
        root = ET.parse(BytesIO(gzip.decompress(r.content))).getroot()
    except Exception as e:
        print(f"Matt's Roku guide not available ({e})")
        return {}
    now, out, added = now_ts(), {}, 0
    for p in root.findall("programme"):
        cid = p.get("channel")
        stop = _epg_ts(p.get("stop", ""))
        if cid in merged and not (stop is not None and stop <= now):
            added += add_xmltv_ns(p)                  # Matt writes onscreen numbers only
            out.setdefault(cid, []).append(p)
    print(f"Matt's guide: xmltv_ns added to {added} programmes (his have onscreen numbers only)")
    return out


def _previous_programmes(merged):
    """Last run's guide (rolling merge), as {channel: [future <programme> elements]}."""
    try:
        with gzip.open(EPG_FILE, "rb") as f:
            root = ET.parse(f).getroot()
    except Exception:
        return {}
    now, out = now_ts(), {}
    for p in root.findall("programme"):
        cid = p.get("channel")
        stop = _epg_ts(p.get("stop", ""))
        if cid in merged and stop is not None and stop > now:
            add_xmltv_ns(p)                           # older runs kept Matt's onscreen-only numbers
            out.setdefault(cid, []).append(p)
    return out


def _group_extras(merged, progs):
    """Extras with no station genre from Roku: file each under the most common genre of its
    own programmes, as long as that genre maps to a group Matt's channels already use."""
    known = {group_of(ch, cid) for cid, ch in merged.items() if not ch.get("extra")}
    need = {cid for cid, ch in merged.items() if ch.get("extra")}
    tally = {cid: collections.Counter() for cid in need}
    for p in progs:
        cid = p.get("channel")
        if cid in tally:
            for c in p.findall("category"):
                if c.text:
                    tally[cid][c.text.strip()] += 1
    for cid in need:
        ch = merged[cid]
        picks = list(ch.get("groups") or []) + [g for g, _ in tally[cid].most_common()]
        grp = next((g for g in picks if group_of({"groups": [g]}) in known), None)
        ch["groups"] = [grp or "Entertainment"]


# ---------------------------------------------------------------------------
# Guide house rules (Dec 2026)
# ---------------------------------------------------------------------------
_YEAR_SEASON = re.compile(r"^S((?:19|20)\d\d)\s*E", re.I)
_FOOTBALL_SEASON = re.compile(r"^S((?:19|20)\d\d)(\d\d)\s*E", re.I)    # Barça 24H: "S202627 E14"
_ONSCREEN = re.compile(r"^S(\d+)\s*E(\d+)", re.I)
_YEAR_PREFIX = re.compile(r"^(?:19|20)\d\d-\s+(?=\D)")          # "2024- PBR Premier Series ..."
_DATE_SUB = re.compile(r"^(\d{1,2})/(\d{1,2})$")                  # The Hill: "12/16"
_JTV_STAMP = re.compile(r"\s*\(([A-Z][a-z]{2})[a-z]*\.?\s+(\d{1,2})(?:st|nd|rd|th)?,\s*\d{4}\s+\d{1,2}:\d{2}\)\s*$")
_NUM_SUB = re.compile(r"^\d{1,3}$")                               # production codes "103", "205"
_MONTHS = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
TITLE_FIX = {"Sunrise on The HIll": "Sunrise on The Hill"}
NO_SE_CHANNEL_PREFIX = ("Vevo",)                                  # S95 E239 etc. are made up
NO_SE_CHANNELS = {"MotoGP"}                                       # race counters; year+race already shown
HILL_NO_SE = {"The Hill News", "The Hill with Blake Burman", "Rising", "DC Daily"}
BLOCK_LABEL_CHANNELS = {"Barça 24H"}
NO_TMDB_TITLES = {"Doctor Who (1963)"}                            # numbered by doctor_who.py instead


def norm_name(s):
    import unicodedata
    s = unicodedata.normalize("NFKD", s or "")
    return re.sub(r"[^a-z0-9]", "", "".join(c for c in s if not unicodedata.combining(c)).lower())


def _double_hyphen(text, dash):
    """"a -- b" / "a--b" -> dash; ids and urls ("x_y--abc", "a/b--c") are left alone."""
    def rep(m):
        before = re.search(r"\S*$", text[:m.start()]).group(0)
        after = re.match(r"\S*", text[m.end():]).group(0)
        if any(ch in before + after for ch in "_/=") and not m.group(0).strip(" -"):
            return m.group(0) if not (m.group(0).startswith(" ") or m.group(0).endswith(" ")) else dash
        return dash
    return re.sub(r"\s*-{2,}\s*", rep, text)


def _drop_se(p):
    for en in p.findall("episode-num"):
        p.remove(en)


def _se(p):
    for en in p.findall("episode-num"):
        if en.get("system") == "onscreen" and en.text:
            m = _ONSCREEN.match(en.text.strip())
            if m:
                return int(m.group(1)), int(m.group(2))
    return None


def house_rules(progs, names):
    """Junk S/E out, useful dates kept, per-channel fixes. names: {channel id: channel name}."""
    n = collections.Counter()
    for p in progs:
        ch = names.get(p.get("channel"), "")
        t = p.find("title")
        title = (t.text or "").strip() if t is not None else ""
        if title in TITLE_FIX:
            title = t.text = TITLE_FIX[title]; n["title fixes"] += 1
        if _YEAR_PREFIX.match(title):
            title = t.text = _YEAR_PREFIX.sub("", title); n["title fixes"] += 1
        st = p.find("sub-title")
        sub = (st.text or "").strip() if st is not None else ""
        se = _se(p)
        onscr = next((en.text for en in p.findall("episode-num") if en.get("system") == "onscreen"), "") or ""

        # 1-2: a year used as the season ("S2026 E350") -> no S/E; the year goes on the
        # episode name when the description has it and the title/episode name don't
        m = _YEAR_SEASON.match(onscr.strip())
        if m:
            _drop_se(p); se = None; n["year-seasons removed"] += 1
            y = m.group(1)
            desc = p.findtext("desc") or ""
            if sub and re.search(rf"\b{y}\b", desc) and y not in title and y not in sub:
                sub = st.text = f"{sub} ({y})"; n["years added"] += 1
        # football seasons ("S202627 E14") -> no S/E; season shown as "2026-27"
        fm = _FOOTBALL_SEASON.match(onscr.strip())
        if fm:
            _drop_se(p); se = None; n["football seasons"] += 1
            label = f"{fm.group(1)}-{fm.group(2)}"
            variants = (label, f"{fm.group(1)}/{fm.group(2)}", f"{fm.group(1)}–{fm.group(2)}",
                        f"{fm.group(1)}-20{fm.group(2)}", f"{fm.group(1)}/20{fm.group(2)}")
            if not any(v in title or v in sub for v in variants):
                if st is not None and sub:
                    sub = st.text = f"{sub} ({label})"
                else:
                    if st is None:
                        st = ET.Element("sub-title", {"lang": "en"})
                        p.insert(list(p).index(t) + 1, st)
                    sub = st.text = f"{label} season"
        # Barça 24H: block-capital labels ("TODOS LOS GOLES | Claudia Pina") -> dropped when they
        # repeat the title, otherwise sentence case ("Partido completo | ...")
        if ch in BLOCK_LABEL_CHANNELS:
            for el, is_title in ((t, True), (st, False)):
                if el is None or not el.text or " | " not in el.text:
                    continue
                label, rest = el.text.split(" | ", 1)
                if not (label.isupper() and len(label) >= 4):
                    continue
                if not is_title and norm_name(label) == norm_name(title):
                    el.text = rest
                else:
                    el.text = label[0] + label[1:].lower() + " | " + rest
                n["block labels"] += 1
            title = (t.text or "").strip()
            sub = (st.text or "").strip() if st is not None else ""
        # 3-4: E00 and absurd episode numbers
        if se and (se[1] == 0 or se[1] > 9999):
            _drop_se(p); se = None; n["E00/absurd removed"] += 1
        # 5, 8: channels whose numbers mean nothing
        if se and (ch.startswith(NO_SE_CHANNEL_PREFIX) or ch in NO_SE_CHANNELS):
            _drop_se(p); se = None; n["channel S/E removed"] += 1
        # 6: The Hill - daily shows lose S/E; "12/16" -> "Dec 16"
        if ch == "The Hill":
            if se and title in HILL_NO_SE:
                _drop_se(p); se = None; n["channel S/E removed"] += 1
            dm = _DATE_SUB.match(sub)
            if dm and 1 <= int(dm.group(1)) <= 12:
                sub = st.text = f"{_MONTHS[int(dm.group(1)) - 1]} {int(dm.group(2))}"; n["air dates"] += 1
        # 7: Jewelry Television - "(Dec 16th, 2026 02:00)" -> "(Dec 16)"
        if sub and _JTV_STAMP.search(sub):
            sub = st.text = _JTV_STAMP.sub(lambda x: f" ({x.group(1)} {int(x.group(2))})", sub); n["air dates"] += 1
        # 11: bare production-code sub-titles next to an S/E
        if st is not None and se and _NUM_SUB.match(sub):
            p.remove(st); st = None; n["number sub-titles removed"] += 1
        # "--": titles and sub-titles keep a spaced hyphen, descriptions get an em dash
        for el, dash in ((t, " - "), (st, " - "), (p.find("desc"), " — ")):
            if el is not None and el.text and "--" in el.text:
                new_text = _double_hyphen(el.text, dash)
                if new_text != el.text:
                    el.text = new_text; n["dashes"] += 1
    print("House rules: " + ", ".join(f"{k} {v}" for k, v in n.items()))


def enrich_episodes(progs, enricher):
    """Missing episode names (TMDB) and missing descriptions (OMDb, then TMDB)."""
    from roku_enrich import tidy_text
    for p in progs:
        se = _se(p)
        if not se or not (1 <= se[0] <= 99):
            continue
        show = (p.findtext("title") or "").strip()
        if show in NO_TMDB_TITLES:
            continue
        st = p.find("sub-title")
        sub = (st.text or "").strip() if st is not None else ""
        # Roku often repeats the title as the episode title, or sends "Episode 12"; those are
        # removed later when the guide is written, so they count as no episode name here
        m = _EPNUM_SUB.match(sub) if sub else None
        need_name = (not sub or sub.lower() == show.lower()
                     or bool(m and (not m.group("show") or m.group("show").strip(" :-–—").lower() == show.lower())))
        d = p.find("desc")
        need_desc = d is None or not (d.text or "").strip()
        if not (need_name or need_desc) or not show:
            continue
        name, ov = enricher.tmdb_episode(show, *se, roku_desc=(d.text or "") if d is not None else "")
        if need_name and name:
            if st is None:
                st = ET.Element("sub-title", {"lang": "en"})
                p.insert(list(p).index(p.find("title")) + 1, st)
            st.text = tidy_text(name)
            enricher.stats["names"] += 1
        if need_desc:
            text = enricher.omdb_episode_plot(show, *se)
            src = "descs_omdb"
            if not text and ov:
                text, src = ov, "descs_tmdb"
            if text:
                if d is None:
                    d = ET.Element("desc", {"lang": "en"})
                    anchor = p.find("sub-title") if p.find("sub-title") is not None else p.find("title")
                    p.insert(list(p).index(anchor) + 1, d)
                d.text = tidy_text(text)
                enricher.stats[src] += 1


def build_epg(merged):
    """Guide per channel, best source first:
         1. Roku itself (app.roku.com) - our own fetch, ~24 h, S/E + descriptions + images
         2. Matt Huisman's Roku guide   - for channels Roku gave nothing for
         3. last run's guide             - so a bad run never blanks a channel
       A lower source also tops up the end of a higher one (its programmes after the
       higher source's last stop). House style applied to all of it."""
    own = {}
    try:
        from roku_guide import fetch_roku_guide
        own = fetch_roku_guide(list(merged), xt)
    except Exception as e:
        print(f"Roku guide skipped this run ({e}); using Matt's guide and the last run's")
    matt = _matt_programmes(merged)
    prev = _previous_programmes(merged)
    now = now_ts()
    used = collections.Counter()
    progs = []
    for cid in merged:
        chosen, last = [], now
        for name, src in (("roku", own), ("matt", matt), ("previous", prev)):
            extra = [p for p in src.get(cid, []) if (_epg_ts(p.get("start", "")) or 0) >= last
                     or (not chosen and (_epg_ts(p.get("stop", "")) or 0) > now)]
            if extra:
                if not chosen:
                    used[name] += 1
                chosen += sorted(extra, key=lambda p: p.get("start"))
                last = max(_epg_ts(p.get("stop", "")) or 0 for p in chosen)
        progs += chosen
    _group_extras(merged, progs)
    print("Guide sources: " + ", ".join(f"{k} {v} channels" for k, v in used.items())
          + f" | none: {len(merged) - sum(used.values())}")

    enricher = None
    try:
        from roku_enrich import Enricher, TMDB_KEY, OMDB_KEY
        if TMDB_KEY or OMDB_KEY:
            enricher = Enricher()
    except Exception as e:
        print(f"TMDB/OMDb enrichment unavailable ({e})")
    try:
        years = load_years()
        movie_chs = {cid for cid, ch in merged.items() if group_of(ch, cid) == "Movies"}
        add_movie_years(progs, years, enricher, movie_chs)
        save_years(years)
    except Exception as e:                            # years are a nicety; never block the guide
        print(f"Movie years skipped: {e}")

    try:
        house_rules(progs, {cid: ch.get("name") or "" for cid, ch in merged.items()})
    except Exception as e:                            # never block the guide
        print(f"House rules skipped: {e}")
    try:
        import doctor_who                             # real story, season and part for Classic Doctor Who
        doctor_who.fix(progs, {cid: ch.get("name") or "" for cid, ch in merged.items()}, ET)
    except Exception as e:
        print(f"Doctor Who fix skipped: {e}")
    if enricher:
        try:
            enrich_episodes(progs, enricher)
            print("TMDB/OMDb: " + ", ".join(f"{k} {v}" for k, v in enricher.stats.items())
                  + f" | TMDB shows looked up this run {enricher.new_shows}"
                  + f" | OMDb used today {enricher.c['omdb_day']['count']}/{900}")
        except Exception as e:
            print(f"Episode enrichment skipped: {e}")
        try:
            enricher.save()
        except Exception as e:
            print(f"roku_meta cache not saved: {e}")

    out = ['<?xml version="1.0" encoding="UTF-8"?>', "<tv>"]
    for cid, ch in merged.items():
        el = f'<channel id="{cid}"><display-name>{xml_escape(ch.get("name") or cid)}</display-name>'
        if ch.get("logo"):
            el += f'<icon src="{xml_escape(ch["logo"])}" />'
        out.append(el + "</channel>")
    deduped = epn = placeholders = inside = ns_added = ep_only = 0
    short_inside = []
    for p in progs:
        p.attrib.pop("roku_cid", None)
        title = (p.findtext("title") or "").strip()
        st = p.find("sub-title")
        sub = (st.text or "").strip() if st is not None else ""
        has_se = p.find("episode-num") is not None
        if st is not None and sub == title:
            p.remove(st)                              # Roku often repeats the title as the episode title
            deduped += 1
        elif st is not None and not has_se and (m := _EP_ONLY_SUB.match(sub)) and _num(m.group(1)) > 0:
            p.remove(st)                              # "Episode 20" with no S/E -> E20 (story "Part N" kept)
            n_ep = _num(m.group(1))
            kids = list(p)
            at = next((i for i, c in enumerate(kids) if c.tag == "rating"), len(kids))
            for i, (system, text) in enumerate((("xmltv_ns", f".{n_ep - 1}."), ("onscreen", f"E{n_ep:02d}"))):
                el = ET.Element("episode-num", {"system": system})
                el.text = text
                p.insert(at + i, el)
            ep_only += 1
        elif st is not None and has_se and _PLACEHOLDER_SUB.match(sub):
            p.remove(st)                              # "Episode One", "Part 4", "Chapter 2" next to an S/E
            placeholders += 1
        elif st is not None and has_se and (m := _EPNUM_SUB.match(sub)) and \
                (not m.group("show") or m.group("show").strip(" :-–—").lower() == title.lower()):
            p.remove(st)                              # "Episode 12" next to S01 E12
            epn += 1
        elif st is not None and "..." not in sub and "…" not in sub and _words(sub) \
                and f" {_words(sub)} " in f" {_words(title)} ":     # "Warrior... Princess" is an episode
            if len(_words(sub).replace(" ", "")) <= 2:
                short_inside.append((title, sub))     # "The Walking Dead" / "A": listed, not dropped
            else:
                p.remove(st)                          # Antiques Roadshow UK / "Antiques Roadshow"
                inside += 1
        for en in p.findall("episode-num"):           # house style: "S04 E09", not "S04E09"
            if en.get("system") == "onscreen" and en.text:
                en.text = _SE.sub(r"\1 \2", en.text.strip())
        ns_added += add_xmltv_ns(p)                   # every onscreen S/E also gets xmltv_ns
        if _HAS_YEAR.search(title):                   # TiviMate prints <date> after the title: no double years
            for d in p.findall("date"):
                p.remove(d)
        out.append(ET.tostring(p, encoding="unicode").strip())
    out.append("</tv>")
    if progs:
        print(f"Guide: {len(progs)} programmes, {deduped} repeated sub-titles, "
              f"{epn} \"Episode N\" sub-titles, {placeholders} placeholder sub-titles "
              f"(Episode One / Part 4 ...) and {inside} sub-titles inside their title removed; "
              f"{ep_only} \"Episode N\" sub-titles with no S/E made episode-only numbers; "
              f"xmltv_ns added at the end to {ns_added}")
        if short_inside:
            c = collections.Counter(short_inside)
            print(f"Short sub-titles inside their title, kept ({sum(c.values())}): "
                  + "; ".join(f"{t} / \"{s}\" x{n}" for (t, s), n in c.most_common(10)))
        return "\n".join(out) + "\n"
    return build_epg_thin(merged)


def _future_programmes(path):
    """Programmes in an existing guide file that haven't finished yet (0 if unreadable)."""
    try:
        with gzip.open(path, "rt", encoding="utf-8") as f:
            text = f.read()
    except Exception:
        return 0
    now = now_ts()
    return sum(1 for s in re.findall(r'<programme[^>]*stop="([^"]+)"', text)
               if (_epg_ts(s) or 0) > now)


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
        if ch.get("extra"):
            rows.append({"id": cid, "name": ch.get("name") or cid, "logo": ch.get("logo") or "",
                         "group": group_of(ch, cid), "status": "geo", "detail": ""})
            continue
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
    n_extra = sum(1 for ch in merged.values() if ch.get("extra"))
    notes = [
        f"No VPN: {sum(1 for ch in merged.values() if not ch.get('extra')):,} channels play through jmp2.uk",
        f"DRM-Unlocked + US VPN: {n_extra:,} extra channels from Roku itself (links remade every run)",
        f"{stats['in_feed']:,} channels in Matt's Roku feed this run; "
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

    extras = {}
    try:
        from roku_streams import fetch_roku_extras
        extras = fetch_roku_extras(set(merged))
    except Exception as e:                       # extras are a bonus; never block Matt's channels
        print(f"Roku extras skipped this run: {e}")
    everything = {**merged, **extras}

    epg = build_epg(everything)                  # first: it also picks the extras' groups
    m3u = build_m3u(everything)

    with open(M3U_FILE, "w", encoding="utf-8") as f:
        f.write(m3u)
    n_prog = epg.count("<programme ")
    if n_prog == 0:
        # Never publish an empty guide: keep the last one (it may still hold current listings)
        n_prog = _future_programmes(EPG_FILE)
        print(f"WARNING: no current listings from Matt this run - keeping the previous {EPG_FILE} "
              f"({n_prog} programmes still to air)")
    else:
        with gzip.open(EPG_FILE, "wt", encoding="utf-8") as f:   # gzipped EPG (TiviMate reads it natively)
            f.write(epg)
    save_state(merged)

    print(f"Wrote {M3U_FILE} ({len(everything)} channels: {len(merged)} via jmp2.uk, "
          f"{len(extras)} extras marked Geoblocked) and {EPG_FILE} ({n_prog} programmes)")
    try:
        write_status(everything, stats, n_prog)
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

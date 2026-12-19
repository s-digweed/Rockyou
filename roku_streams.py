"""
Rockyou's extra channels: every live channel on The Roku Channel that Matt Huisman's
feed doesn't carry (~570 on Dec 14 2026), with stream links straight from Roku.

They play in TiviMate with a US VPN (Roku's Widevine licence server only answers US
addresses), so they're named "Name (Geoblocked)" and filed under their real genre.

Why DRM matters: jmp2.uk (Matt's link service) only knows his ~260 channels,
and the HLS links Roku hands out for the rest start and then go black in TiviMate
(encrypted). So for each channel we ask Roku for its DASH + Widevine version first,
which TiviMate can try to play with the licence URL in #KODIPROP lines, and fall back
to the HLS link only when Roku has no DASH version.

Roku's links expire after a few hours, so these are remade on every run (every 3 h).
Play ids (the code Roku needs to make a link) rarely change, so they're cached in
roku_playids.json.gz and only looked up for channels that are new or whose id stopped working.

Calls (the same ones the Roku web player makes):
  GET  /api/v4/epg                                -> every live station
  GET  /api/v2/homescreen/content/<station>       -> its play id
  POST /api/v3/playback                           -> a stream link (+ Widevine licence URL)
Gentle: 3 requests at a time, and everything stops at the first 403/429.
"""
import base64
import gzip
import json
import re
import time
from concurrent.futures import ThreadPoolExecutor
from threading import Event
from urllib.parse import quote

import requests

from roku_guide import BASE, UA, _Session

STATIONS_URL = f"{BASE}/api/v4/epg"
CONTENT_URL = (f"{BASE}/api/v2/homescreen/content/"
               + "{}")
CONTENT_ID = "https://content.sr.roku.com/content/v1/roku-trc/{}"
PLAYBACK_URL = f"{BASE}/api/v3/playback"
PLAYIDS_FILE = "roku_playids.json.gz"
WORKERS = 3

# Paid add-on channels inside The Roku Channel: never free, so left out.
SUBSCRIPTION = re.compile(r"\b(HBO|Max|Sundance Now|Paramount\+?|Starz|Showtime|MGM\+?|AMC\+)\b", re.I)


def _load_playids():
    try:
        with gzip.open(PLAYIDS_FILE, "rt", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def _save_playids(cache):
    try:
        with gzip.open(PLAYIDS_FILE, "wt", encoding="utf-8") as f:
            json.dump(cache, f)
    except OSError as e:
        print(f"Play-id cache not saved: {e}")


def _logo(st):
    """First image URL in the station's image map, preferring logos."""
    found = []

    def walk(v, key=""):
        if isinstance(v, dict):
            for k, x in v.items():
                walk(x, f"{key}.{k}".lower())
        elif isinstance(v, list):
            for x in v:
                walk(x, key)
        elif isinstance(v, str) and v.startswith("http") and re.search(r"\.(png|jpe?g|webp)|image", v, re.I):
            found.append((0 if "logo" in key else 1, v))

    walk(st.get("imageMap") or st.get("images") or {})
    return sorted(found)[0][1] if found else ""


def _is_dash(play_id):
    try:
        dec = base64.b64decode(play_id.split(".", 1)[1] + "==").decode("utf-8", "replace").lower()
    except Exception:
        return False
    return "dash" in dec or "widevine" in dec


def fetch_roku_extras(known_ids):
    """-> {station id: channel dict} for every free Roku station not in known_ids.
    Each dict: name, logo, groups (Roku's station genres, often empty - rockyou.py then
    picks a group from the channel's guide), url, lic (Widevine licence URL or ""), extra=True."""
    sess = _Session()
    sess.open()
    hdr = sess.headers()
    r = sess.s.get(STATIONS_URL, headers=hdr, timeout=30)
    r.raise_for_status()
    stations = []
    for col in r.json().get("collections", []):
        st = (col.get("features") or {}).get("station") or {}
        meta = st.get("meta") or {}
        sid = meta.get("id")
        name = (st.get("title") or meta.get("title") or "").strip()
        if not sid or sid in known_ids or not name or SUBSCRIPTION.search(name):
            continue
        vo = st.get("viewOptions") or []
        genres = [g.strip()[0].upper() + g.strip()[1:] for g in (st.get("genres") or meta.get("genres") or [])
                  if isinstance(g, str) and g.strip()
                  and not re.search(r"_|^[a-z0-9]+(-[a-z0-9]+)+$", g.strip())]   # skip internal tags
        stations.append({"id": sid, "name": name, "logo": _logo(st), "genres": genres,
                         "pid": vo[0].get("playId") if vo else None})
    print(f"Roku extras: {len(stations)} free stations not in Matt's feed")

    cache = _load_playids()
    stop = Event()
    tally = {"dash": 0, "hls": 0, "no stream": 0, "failed": 0, "blocked": 0}

    def get(url):
        return sess.s.get(url, headers=hdr, timeout=15)

    def post(body):
        return sess.s.post(PLAYBACK_URL, headers=hdr, json=body, timeout=15)

    def play_id(sid, fresh=False):
        if not fresh and cache.get(sid):
            return cache[sid]
        rr = get(CONTENT_URL.format(quote(CONTENT_ID.format(sid), safe="")))
        if rr.status_code in (403, 429):
            stop.set(); return None
        if rr.status_code != 200:
            return None
        try:
            pid = ((rr.json().get("viewOptions") or [{}])[0]).get("playId")
        except ValueError:
            pid = None
        if pid:
            cache[sid] = pid
        return pid

    def link(sid, pid, fmt):
        body = {"rokuId": sid, "playId": pid, "mediaFormat": fmt, "drmType": "widevine",
                "quality": "fhd", "bifUrl": None, "adPolicyId": "", "providerId": "rokuavod",
                "playbackContextParams": f"sessionId={sess.s.cookies.get('_usn', 'rockyou')}"
                                         "&pageId=trc-us-live-ml-page-en-current&isNewSession=0&idType=roku-trc"}
        rr = post(body)
        if rr.status_code in (403, 429):
            stop.set(); return None, ""
        if rr.status_code != 200:
            return None, ""
        try:
            j = rr.json()
        except ValueError:
            return None, ""
        lic = ((j.get("drm") or {}).get("widevine") or {}).get("licenseServer") or j.get("licenseUrl") or ""
        return j.get("url") or None, lic

    def one(st):
        if stop.is_set():
            return st, None
        sid = st["id"]
        try:
            pid = play_id(sid) or (None if stop.is_set() else st["pid"])
            if not pid:
                return st, "blocked" if stop.is_set() else "no stream"
            url, lic = link(sid, pid, "mpeg-dash")             # Widevine DASH: TiviMate's best chance
            if not url and not stop.is_set():
                url, lic = link(sid, pid, "m3u")               # HLS fallback (plays black in TiviMate so far)
            if not url and not stop.is_set() and sid in cache:  # cached play id may have gone stale
                pid = play_id(sid, fresh=True)
                if pid:
                    url, lic = link(sid, pid, "mpeg-dash" if _is_dash(pid) else "m3u")
        except requests.RequestException:
            return st, "failed"
        if stop.is_set() and not url:
            return st, "blocked"
        if not url:
            return st, "no stream"
        return st, {"url": url, "lic": lic, "dash": ".mpd" in url.split("?")[0] or bool(lic)}

    out = {}
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        for st, res in ex.map(one, stations):
            if res is None:
                tally["blocked"] += 1
            elif isinstance(res, str):
                tally[res] += 1
            else:
                tally["dash" if res["dash"] else "hls"] += 1
                out[st["id"]] = {"name": st["name"], "logo": st["logo"], "groups": st["genres"],
                                 "url": res["url"], "lic": res["lic"], "dash": res["dash"],
                                 "extra": True}
    _save_playids(cache)
    print("Roku extras: " + ", ".join(f"{v} {k}" for k, v in tally.items() if v)
          + (" - Roku said slow down (403/429), the rest wait for the next run" if tally["blocked"] else ""))
    return out

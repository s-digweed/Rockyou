"""
Rockyou's own Roku guide: listings straight from The Roku Channel (app.roku.com),
so the guide no longer depends on Matt Huisman's Roku scraper.

Same calls the Roku web player makes (proven from GitHub's runners on Dec 14 2026):
  1. GET  app.roku.com/                 -> session cookies
  2. GET  /api/v1/csrf                  -> csrf token
  3. GET  /api/v4/epg/<station id>      -> ~24 h of listings for one channel
Station ids are the same 32-character ids Rockyou uses as tvg-ids.

Gentle on purpose: 3 requests at a time, and the whole fetch stops at the first
403/429 (Roku saying "slow down"); whatever came back before that is still used.
"""
import time
import uuid
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from threading import Event

import requests

BASE = "https://app.roku.com"
HOME = f"{BASE}/"
CSRF_URL = f"{BASE}/api/v1/csrf"
SCHEDULE = f"{BASE}/api/v4/epg/{{sid}}"
INCLUDE = ("seasonNumber,episodeNumber,description,descriptions,title,"
           "imageMap.gridEpg,series.title,parentalRatings,contentRatingClass,genres")
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/145.0.0.0 Safari/537.36")
WORKERS = 3


class _Session:
    def __init__(self):
        self.s = requests.Session()
        self.s.headers.update({"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9"})
        self.csrf = None
        self.rida = str(uuid.uuid4())

    def open(self):
        for attempt in range(3):
            r = self.s.get(HOME, timeout=20, headers={
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Sec-Fetch-Dest": "document", "Sec-Fetch-Mode": "navigate",
                "Sec-Fetch-Site": "none", "Upgrade-Insecure-Requests": "1"})
            if r.status_code == 200:
                break
            self.s.close(); time.sleep(2 ** attempt)
        else:
            raise RuntimeError(f"Roku home page refused (HTTP {r.status_code})")
        for attempt in range(4):
            r = self.s.get(CSRF_URL, timeout=15)
            if r.status_code == 200:
                try:
                    self.csrf = r.json().get("csrf")
                except ValueError:
                    self.csrf = None
                if self.csrf:
                    return
            time.sleep(2 ** attempt)
        raise RuntimeError("Roku gave no csrf token")

    def headers(self):
        h = {"csrf-token": self.csrf or "", "origin": BASE, "referer": HOME,
             "content-type": "application/json",
             "x-roku-reserved-amoeba-ids": "", "x-roku-reserved-culture-code": "en-US",
             "x-roku-reserved-experiment-configs": "e30=", "x-roku-reserved-experiment-state": "W10=",
             "x-roku-reserved-lat": "0", "x-roku-reserved-rida": self.rida,
             "x-roku-reserved-time-zone-offset": "+00:00"}
        usn = self.s.cookies.get("_usn")
        if usn:
            h["x-roku-reserved-session-id"] = usn
        return h


def _text(v):
    if isinstance(v, dict):
        v = v.get("text")
    return v.strip() if isinstance(v, str) else ""


def _programme(cid, start, end, c, xt):
    """One Roku listing -> an XMLTV <programme> element (house style applied later)."""
    series = (c.get("series") or {}).get("title") or ""
    ep_title = c.get("title") or ""
    title = series or ep_title or "Unknown"
    p = ET.Element("programme", {"start": xt(start), "stop": xt(end), "channel": cid})
    ET.SubElement(p, "title", {"lang": "en"}).text = title
    if series and ep_title and ep_title.strip() != series.strip():
        ET.SubElement(p, "sub-title", {"lang": "en"}).text = ep_title
    descs = c.get("descriptions") or {}
    desc = next((_text(descs.get(k)) for k in ("250", "100", "60", "40") if _text(descs.get(k))), "") \
        or _text(c.get("description"))
    if desc:
        ET.SubElement(p, "desc", {"lang": "en"}).text = desc
    for g in c.get("genres") or []:
        if isinstance(g, str) and g.strip():
            ET.SubElement(p, "category", {"lang": "en"}).text = g.strip()[0].upper() + g.strip()[1:]
    img = ((c.get("imageMap") or {}).get("gridEpg") or {}).get("path")
    if img:
        ET.SubElement(p, "icon", {"src": img})
    try:
        s, e = int(c.get("seasonNumber") or 0), int(c.get("episodeNumber") or 0)
    except (TypeError, ValueError):
        s = e = 0
    if s and e:
        ET.SubElement(p, "episode-num", {"system": "xmltv_ns"}).text = f"{s - 1}.{e - 1}."
        ET.SubElement(p, "episode-num", {"system": "onscreen"}).text = f"S{s:02d} E{e:02d}"
    ratings = c.get("parentalRatings") or []
    if ratings and isinstance(ratings[0], dict) and ratings[0].get("code"):
        ET.SubElement(ET.SubElement(p, "rating"), "value").text = ratings[0]["code"]
    cont_id = (c.get("meta") or {}).get("id")
    if cont_id:
        p.set("roku_cid", str(cont_id))          # for film years; removed before writing
    return p


def fetch_roku_guide(channel_ids, xt):
    """-> {channel id: [<programme> elements, sorted]} for every channel Roku answered for."""
    sess = _Session()
    sess.open()
    headers = sess.headers()
    cookies = sess.s.cookies.get_dict()
    stop = Event()
    now = datetime.now(timezone.utc)
    stats = {"ok": 0, "empty": 0, "failed": 0, "blocked": 0}

    def one(cid):
        if stop.is_set():
            return cid, None
        try:
            r = requests.get(SCHEDULE.format(sid=cid), timeout=20, cookies=cookies,
                             headers={"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9", **headers},
                             params={"tpl_date": now.strftime("%Y-%m-%d"), "tpl_hour": now.hour,
                                     "include": INCLUDE, "expand": "series"})
        except requests.RequestException:
            return cid, "failed"
        if r.status_code in (403, 429):
            stop.set()
            return cid, "blocked"
        if r.status_code != 200:
            return cid, "failed"
        try:
            view = r.json().get("view") or []
        except ValueError:
            return cid, "failed"
        progs = []
        for entry in view:
            w = (entry.get("features") or {}).get("otaOptions") or {}
            try:
                a, b = int(w["start"]), int(w["end"])
            except (KeyError, TypeError, ValueError):
                continue
            if b > a:
                progs.append(_programme(cid, a, b, entry.get("content") or {}, xt))
        return cid, sorted(progs, key=lambda p: p.get("start"))

    out = {}
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        for cid, res in ex.map(one, channel_ids):
            if res is None:
                continue
            if isinstance(res, str):
                stats[res] += 1
            elif res:
                out[cid] = res; stats["ok"] += 1
            else:
                stats["empty"] += 1
    skipped = len(channel_ids) - sum(stats.values())
    print(f"Roku guide: {stats['ok']} channels with listings, {stats['empty']} with none, "
          f"{stats['failed']} failed" + (f", Roku said slow down (403/429) - {skipped} not asked this run"
                                         if stats["blocked"] else ""))
    return out

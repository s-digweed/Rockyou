"""
Rockyou guide enrichment from TMDB and OMDb (secrets TMDB_API_KEY, OMDB_API_KEY).

  * Episode names: programmes with a normal S/E (S01-S99) but no episode name get it
    from TMDB (one season fetch covers every episode of that season). Kept only when
    Roku's description and TMDB's share a real word (or one of them is missing), never
    on a Spanish description, never a placeholder or air date ("TBA", "Tuesday April
    11 2023"); "Name (1)" becomes "Name: Part 1".
  * Descriptions: only where Roku sent none. OMDb first (shorter), TMDB if OMDb has
    nothing. OMDb's generic show plot is never used for an episode.
  * Movie years: when Roku has no year, TMDB (Spanish + English title search), then
    OMDb. Used only on an exact title match with a single clear answer.

Everything is cached in roku_meta.json.gz (safe to delete; refills). OMDb is capped
at OMDB_DAILY_CAP lookups per UTC day so the free key is never blocked. With no keys
set, every step is skipped and the guide builds as before.
"""
import gzip
import json
import os
import re
import time
import unicodedata
from datetime import datetime, timezone

import requests

CACHE_FILE = "roku_meta.json.gz"
TMDB = "https://api.themoviedb.org/3"
OMDB = "https://www.omdbapi.com/"
OMDB_DAILY_CAP = 900
TMDB_NEW_SHOWS_PER_RUN = 2000
RETRY_MISS_DAYS = 7
TIMEOUT = 15
TMDB_PAUSE = 0.12            # ~8 requests a second, well under TMDB's limit

TMDB_KEY = os.getenv("TMDB_API_KEY", "").strip()
OMDB_KEY = os.getenv("OMDB_API_KEY", "").strip()
_GENERIC_EP = re.compile(r"^(?:episode|ep\.?|episodio|chapter|part)\s*\d+$", re.I)
_MONTH = r"(?:jan|feb|mar|apr|may|jun|jul|aug|sep|sept|oct|nov|dec)[a-z]*\.?"
_JUNK_NAME = re.compile(                         # TMDB placeholders and air dates, not names
    r"^(?:tba|tbd|tbc|untitled(?: episode)?|"
    rf"(?:(?:mon|tues|wednes|thurs|fri|satur|sun)day,?\s+)?{_MONTH}\s+\d{{1,2}}(?:st|nd|rd|th)?,?\s+\d{{4}}|"
    rf"\d{{1,2}}\s+{_MONTH},?\s+\d{{4}}|"
    r"\d{4}-\d{2}-\d{2}|\d{1,2}/\d{1,2}/\d{2,4})$", re.I)
# Weekly shows whose episode name IS the air date ("October 7th, 2025: Showdown"): kept as is
DATED_SHOWS = {"wwenxt"}
_PAREN_PART = re.compile(r"\s*\((?:part\s*)?(\d{1,2})(?:\s*of\s*\d{1,2})?\)\s*$", re.I)
_ES_WORDS = set("el la los las y de del que en un una con por para su sus se al lo es".split())
_EN_WORDS = set("the and of to in a an with for his her their is on at by from".split())


def norm(s):
    s = unicodedata.normalize("NFKD", s or "")
    s = "".join(c for c in s if not unicodedata.combining(c)).lower().replace("&", "and")
    return re.sub(r"[^a-z0-9]", "", s)


def tidy_text(s):
    """House rules for fetched text: "--" -> " — ", doubled quotes -> single pair."""
    if not s:
        return s
    s = re.sub(r"\s*-{2,}\s*", " — ", s.strip())
    s = re.sub(r'""(.+?)""', r'"\1"', s)
    return s


_STOP = set("""about above after again against also among and another around because been before being
below between both came come could does doing down during each even every from further gets give goes
have having here into just like made make many more most much must only other over said same should since
some still such take than that their them then there these they this those through under until very want
were what when where which while will with would your after while season episode series show""".split())


def _words(text):
    return {w for w in re.findall(r"[a-z]{4,}", unicodedata.normalize("NFKD", text or "").lower())
            if w not in _STOP}


def shared_words(a, b):
    return len(_words(a) & _words(b))


def looks_spanish(text):
    """True for a description written in Spanish (Roku's Latino channels)."""
    toks = re.findall(r"[a-záéíóúñü]+", (text or "").lower())
    es = sum(t in _ES_WORDS for t in toks)
    return es >= 3 and es > sum(t in _EN_WORDS for t in toks)


def tidy_name(name):
    """TMDB episode name in house style: "A New Life (1)" -> "A New Life: Part 1",
    "Pregnancy : Decision" -> "Pregnancy: Decision", "December, 16, 2025" -> "December 16, 2025"."""
    name = _PAREN_PART.sub(lambda m: f": Part {int(m.group(1))}", (name or "").strip())
    name = re.sub(r"\s+:\s*", ": ", name)
    return re.sub(r"\b(January|February|March|April|May|June|July|August|September|October|November|December),"
                  r"\s+(\d{1,2})\b", r"\1 \2", name)


_SUFFIXES = {"", "e", "s", "es", "ed", "d", "ing", "er", "ers", "ion", "ions", "ation", "ations",
             "ment", "ments", "ly"}


def _same_root(a, b):
    """'model' ~ 'modelling', 'investigate' ~ 'investigation': a shared start of 5+ letters where
    what's left of each word is only an ending (a doubled last letter allowed, 'modelLing').
    'break' / 'breakfast' don't match ('fast' isn't an ending)."""
    if a == b:
        return True
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1
    if n < 5:
        return False
    ra, rb = a[n:], b[n:]
    if ra[:1] == a[n - 1:n] and ra[1:] in _SUFFIXES:   # doubled consonant: model-ling
        ra = ra[1:]
    if rb[:1] == b[n - 1:n] and rb[1:] in _SUFFIXES:
        rb = rb[1:]
    return ra in _SUFFIXES and rb in _SUFFIXES


def root_shared(a, b):
    """How many real words of a have a same-root word in b (the exact-word test, loosened)."""
    wb = [w for w in _words(b) if len(w) >= 5]
    return sum(1 for w in _words(a) if len(w) >= 5 and any(_same_root(w, x) for x in wb))


_PART_NAME = re.compile(r"^(.*): Part (\d+)$")


def continues_story(name, prev_name):
    """True when name is the next part of prev_name's story ("Ghosts: Part 1" -> "Ghosts: Part 2")."""
    m, p = _PART_NAME.match(tidy_name(name)), _PART_NAME.match(tidy_name(prev_name))
    return bool(m and p and norm(m.group(1)) == norm(p.group(1)) and int(m.group(2)) == int(p.group(2)) + 1)


def desc_match(a, b):
    """True when two descriptions share enough real words to be the same episode."""
    wa, wb = _words(a), _words(b)
    if not wa or not wb:
        return False
    shared = len(wa & wb)
    return shared >= 3 or shared / min(len(wa), len(wb)) >= 0.3


class Enricher:
    def __init__(self):
        try:
            with gzip.open(CACHE_FILE, "rt", encoding="utf-8") as f:
                self.c = json.load(f)
        except Exception:
            self.c = {}
        for k in ("tmdb_show", "tmdb_season", "omdb_ep", "omdb_show", "movie_year"):
            self.c.setdefault(k, {})
        day = datetime.now(timezone.utc).strftime("%Y-%m-%d")
        if self.c.get("omdb_day", {}).get("date") != day:
            self.c["omdb_day"] = {"date": day, "count": 0}
        self.now = int(time.time())
        self.http = requests.Session()
        self.new_shows = 0
        self.stats = dict(names=0, descs_omdb=0, descs_tmdb=0)

    def save(self):
        with gzip.open(CACHE_FILE, "wt", encoding="utf-8") as f:
            json.dump(self.c, f, separators=(",", ":"))

    # ── HTTP ────────────────────────────────────────────────────────────────
    def _tmdb(self, path, **params):
        """GET with retries: TMDB refuses bursts (429) and sometimes times out. Every request
        is spaced out a little; a call that still fails is counted (and not cached)."""
        if not TMDB_KEY:
            return None
        for attempt in range(4):
            time.sleep(TMDB_PAUSE)
            try:
                r = self.http.get(TMDB + path, params={"api_key": TMDB_KEY, **params}, timeout=TIMEOUT)
            except Exception:
                r = None
            if r is not None and r.status_code == 200:
                try:
                    return r.json()
                except ValueError:
                    break
            if r is not None and r.status_code == 404:
                return {}                                  # genuinely not there: cache as a miss
            wait = 2 ** attempt
            if r is not None and r.status_code == 429:
                try:
                    wait = max(wait, int(r.headers.get("Retry-After", wait)))
                except ValueError:
                    pass
            time.sleep(wait)
        self.stats["tmdb_failed"] = self.stats.get("tmdb_failed", 0) + 1
        return None

    def _omdb(self, **params):
        if not OMDB_KEY or self.c["omdb_day"]["count"] >= OMDB_DAILY_CAP:
            return None
        self.c["omdb_day"]["count"] += 1
        try:
            r = requests.get(OMDB, params={"apikey": OMDB_KEY, **params}, timeout=TIMEOUT)
            j = r.json() if r.status_code == 200 else None
            return j if j and j.get("Response") == "True" else {}
        except Exception:
            return None

    def _fresh_miss(self, rec):
        return isinstance(rec, list) and rec and rec[0] in (0, "") and self.now - rec[-1] < RETRY_MISS_DAYS * 86400

    # ── TMDB TV ─────────────────────────────────────────────────────────────
    def tmdb_show_ids(self, show):
        """Every TMDB show whose name matches exactly, most popular first."""
        key = norm(show)
        rec = self.c["tmdb_show"].get(key)
        if isinstance(rec, dict) and (rec.get("ids") or self.now - rec.get("t", 0) < RETRY_MISS_DAYS * 86400):
            return rec.get("ids") or []
        if self.new_shows >= TMDB_NEW_SHOWS_PER_RUN or not TMDB_KEY:
            return []
        self.new_shows += 1
        j = self._tmdb("/search/tv", query=show)
        if j is None:
            return []
        ids = [x["id"] for x in j.get("results") or []
               if norm(x.get("name")) == key or norm(x.get("original_name")) == key]
        self.c["tmdb_show"][key] = {"ids": ids, "t": self.now}
        return ids

    def _season(self, sid, s):
        k = f"{sid}|{s}"
        rec = self.c["tmdb_season"].get(k)
        if rec is None or (not rec.get("eps") and self.now - rec.get("t", 0) > RETRY_MISS_DAYS * 86400):
            j = self._tmdb(f"/tv/{sid}/season/{s}")
            eps = {}
            for ep in (j or {}).get("episodes") or []:
                eps[str(ep.get("episode_number"))] = [ep.get("name") or "", ep.get("overview") or ""]
            rec = {"eps": eps, "t": self.now}
            if j is not None:
                self.c["tmdb_season"][k] = rec
        return rec.get("eps") or {}

    def tmdb_episode(self, show, s, e, roku_desc=""):
        """-> (name, overview) or ("", "").
        One TMDB show with this name: use it. Several (Ghosts US/UK, Love Thy Neighbor 1973/2013):
        use the only one that has this S/E, else the one whose episode description clearly best
        matches Roku's (2+ shared words, no tie). Otherwise nothing."""
        ids = self.tmdb_show_ids(show)
        cands = []
        for sid in ids:
            name, ov = self._season(sid, s).get(str(e), ["", ""])
            if name or ov:
                cands.append((name, ov, sid))
        if not cands:
            return "", ""
        if len(ids) == 1 or len(cands) == 1:
            name, ov, sid = cands[0]
        else:
            scored = sorted(((shared_words(roku_desc, ov), i) for i, (_, ov, _s) in enumerate(cands)), reverse=True)
            best, second = scored[0][0], (scored[1][0] if len(scored) > 1 else -1)
            if best < 2 or best == second:
                return "", ""
            name, ov, sid = cands[scored[0][1]]
        dated = norm(show) in DATED_SHOWS
        if _GENERIC_EP.match(name or "") or norm(name) == norm(show) \
                or (not dated and _JUNK_NAME.match((name or "").strip())):
            name = ""
        # A name only stays when it can be trusted to be this episode's: Roku's numbering
        # sometimes differs from TMDB's (The Lone Ranger, NYPD Blue, Doc Martin), which
        # would put a neighbouring episode's name on. So when both descriptions exist they
        # must share at least one real word; a Spanish description can't be compared, so
        # the name is left off there too.
        if name and not dated and len(_words(roku_desc)) >= 4:
            if looks_spanish(roku_desc):
                name = ""; self.stats["names_dropped_spanish"] = self.stats.get("names_dropped_spanish", 0) + 1
            elif len(_words(ov)) >= 4 and not shared_words(roku_desc, ov):
                # Two ways a correct name survives a no-shared-word mismatch:
                #  A. it's the next part of the previous episode's story ("Ghosts: Part 1" -> "Part 2"),
                #     which proves Roku's numbering lines up with TMDB's here (DCI Banks S04 E06);
                #  B. the descriptions share a word root ("model" ~ "modelling": Death in Paradise).
                prev = self._season(sid, s).get(str(e - 1), ["", ""])[0] if e > 1 else ""
                if continues_story(name, prev):
                    self.stats["names_kept_part"] = self.stats.get("names_kept_part", 0) + 1
                elif root_shared(roku_desc, ov):
                    self.stats["names_kept_root"] = self.stats.get("names_kept_root", 0) + 1
                else:
                    name = ""; self.stats["names_dropped_mismatch"] = self.stats.get("names_dropped_mismatch", 0) + 1
        return tidy_name(name), ov

    # ── OMDb TV ─────────────────────────────────────────────────────────────
    def omdb_episode_plot(self, show, s, e):
        k = f"{norm(show)}|{s}|{e}"
        rec = self.c["omdb_ep"].get(k)
        if rec is not None and (rec[0] or self._fresh_miss(rec)):
            return rec[0]
        j = self._omdb(t=show, Season=s, Episode=e, plot="short")
        if j is None:                                   # capped / error: try again another day
            return ""
        plot = (j or {}).get("Plot") or ""
        if plot == "N/A" or norm(plot) == norm(self.omdb_show_plot(show)):
            plot = ""                                   # never the show's generic blurb
        self.c["omdb_ep"][k] = [plot, self.now]
        return plot

    def omdb_show_plot(self, show):
        k = norm(show)
        if k in self.c["omdb_show"]:
            return self.c["omdb_show"][k]
        j = self._omdb(t=show, type="series", plot="short")
        if j is None:
            return ""
        plot = (j or {}).get("Plot") or ""
        self.c["omdb_show"][k] = "" if plot == "N/A" else plot
        return self.c["omdb_show"][k]

    # ── Movie years ─────────────────────────────────────────────────────────
    def movie_year(self, title):
        key = norm(title)
        rec = self.c["movie_year"].get(key)
        if rec is not None and (rec[0] or self._fresh_miss(rec)):
            return rec[0]
        year = 0
        for lang in ("es-MX", "en-US"):
            j = self._tmdb("/search/movie", query=title, language=lang)
            if j is None:
                continue
            exact = {(x.get("release_date") or "")[:4] for x in j.get("results") or []
                     if key in (norm(x.get("title")), norm(x.get("original_title")))
                     and (x.get("release_date") or "")[:4].isdigit()}
            if len(exact) == 1:                         # one clear answer only
                year = int(exact.pop()); break
        if not year:
            j = self._omdb(t=title, type="movie")
            if j and norm(j.get("Title")) == key and str(j.get("Year", ""))[:4].isdigit():
                year = int(str(j["Year"])[:4])
        if year > datetime.now(timezone.utc).year:
            year = 0
        self.c["movie_year"][key] = [year, self.now]
        return year

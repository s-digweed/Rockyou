"""
Doctor Who (1963-1989) on Roku's "Classic Doctor Who" channel.

Roku's numbers on that channel are not seasons: "S13 E02" means story 13, part 2
(The Web Planet, part 2). From story 110 on Roku counts one higher than Wikipedia
because it includes the unfinished Shada, and "S144" is The Trial of a Time Lord as
one 14-part story. About a dozen stories arrive as "S01 E01-06" or with no number;
those are recognised from words in their descriptions.

What the guide gets:
  title      "Doctor Who (1963)"
  sub-title  "The Web Planet: Part 2"
  S/E        the real broadcast numbering, "S02 E17" (part 2 of The Web Planet is
             the 17th episode of Season 2, as TMDB counts)
  desc       Roku's, without the "(2/6)" it starts with
A story Roku shows in a different number of parts than the broadcast (a re-edit)
keeps "Story: Part N" but no S/E; a part that can't be identified keeps "Part N".
TMDB is not used for these listings.

Story list: Wikipedia, "List of Doctor Who episodes (1963-1989)" (Dec 2026).
"""
import re

CHANNEL = "Classic Doctor Who"
TITLE = "Doctor Who (1963)"

# Wikipedia story number: (season, story, parts[, the episode's own title, seasons 1-3])
STORIES = {
    "1": (1, "An Unearthly Child", 4, ["An Unearthly Child", "The Cave of Skulls", "The Forest of Fear", "The Firemaker"]),
    "2": (1, "The Daleks", 7, ["The Dead Planet", "The Survivors", "The Escape", "The Ambush", "The Expedition", "The Ordeal", "The Rescue"]),
    "3": (1, "The Edge of Destruction", 2, ["The Edge of Destruction", "The Brink of Disaster"]),
    "4": (1, "Marco Polo", 7, ["The Roof of the World", "The Singing Sands", "Five Hundred Eyes", "The Wall of Lies", "Rider from Shang-Tu", "Mighty Kublai Khan", "Assassin at Peking"]),
    "5": (1, "The Keys of Marinus", 6, ["The Sea of Death", "The Velvet Web", "The Screaming Jungle", "The Snows of Terror", "Sentence of Death", "The Keys of Marinus"]),
    "6": (1, "The Aztecs", 4, ["The Temple of Evil", "The Warriors of Death", "The Bride of Sacrifice", "The Day of Darkness"]),
    "7": (1, "The Sensorites", 6, ["Strangers in Space", "The Unwilling Warriors", "Hidden Danger", "A Race Against Death", "Kidnap", "A Desperate Venture"]),
    "8": (1, "The Reign of Terror", 6, ["A Land of Fear", "Guests of Madame Guillotine", "A Change of Identity", "The Tyrant of France", "A Bargain of Necessity", "Prisoners of Conciergerie"]),
    "9": (2, "Planet of Giants", 3, ["Planet of Giants", "Dangerous Journey", "Crisis"]),
    "10": (2, "The Dalek Invasion of Earth", 6, ["World's End", "The Daleks", "Day of Reckoning", "The End of Tomorrow", "The Waking Ally", "Flashpoint"]),
    "11": (2, "The Rescue", 2, ["The Powerful Enemy", "Desperate Measures"]),
    "12": (2, "The Romans", 4, ["The Slave Traders", "All Roads Lead to Rome", "Conspiracy", "Inferno"]),
    "13": (2, "The Web Planet", 6, ["The Web Planet", "The Zarbi", "Escape to Danger", "Crater of Needles", "Invasion", "The Centre"]),
    "14": (2, "The Crusade", 4, ["The Lion", "The Knight of Jaffa", "The Wheel of Fortune", "The Warlords"]),
    "15": (2, "The Space Museum", 4, ["The Space Museum", "The Dimensions of Time", "The Search", "The Final Phase"]),
    "16": (2, "The Chase", 6, ["The Executioners", "The Death of Time", "Flight Through Eternity", "Journey into Terror", "The Death of Doctor Who", "The Planet of Decision"]),
    "17": (2, "The Time Meddler", 4, ["The Watcher", "The Meddling Monk", "A Battle of Wits", "Checkmate"]),
    "18": (3, "Galaxy 4", 4, ["Four Hundred Dawns", "Trap of Steel", "Air Lock", "The Exploding Planet"]),
    "19": (3, "Mission to the Unknown", 1, ["N/A"]),
    "20": (3, "The Myth Makers", 4, ["Temple of Secrets", "Small Prophet, Quick Return", "Death of a Spy", "Horse of Destruction"]),
    "21": (3, "The Daleks' Master Plan", 12, ["The Nightmare Begins", "Day of Armageddon", "Devil's Planet", "The Traitors", "Counter Plot", "Coronas of the Sun", "The Feast of Steven", "Volcano", "Golden Death", "Escape Switch", "The Abandoned Planet", "Destruction of Time"]),
    "22": (3, "The Massacre", 4, ["War of God", "The Sea Beggar", "Priest of Death", "Bell of Doom"]),
    "23": (3, "The Ark", 4, ["The Steel Sky", "The Plague", "The Return", "The Bomb"]),
    "24": (3, "The Celestial Toymaker", 4, ["The Celestial Toyroom", "The Hall of Dolls", "The Dancing Floor", "The Final Test"]),
    "25": (3, "The Gunfighters", 4, ["A Holiday for the Doctor", "Don't Shoot the Pianist", "Johnny Ringo", "The O.K. Corral"]),
    "26": (3, "The Savages", 4),
    "27": (3, "The War Machines", 4),
    "28": (4, "The Smugglers", 4),
    "29": (4, "The Tenth Planet", 4),
    "30": (4, "The Power of the Daleks", 6),
    "31": (4, "The Highlanders", 4),
    "32": (4, "The Underwater Menace", 4),
    "33": (4, "The Moonbase", 4),
    "34": (4, "The Macra Terror", 4),
    "35": (4, "The Faceless Ones", 6),
    "36": (4, "The Evil of the Daleks", 7),
    "37": (5, "The Tomb of the Cybermen", 4),
    "38": (5, "The Abominable Snowmen", 6),
    "39": (5, "The Ice Warriors", 6),
    "40": (5, "The Enemy of the World", 6),
    "41": (5, "The Web of Fear", 6),
    "42": (5, "Fury from the Deep", 6),
    "43": (5, "The Wheel in Space", 6),
    "44": (6, "The Dominators", 5),
    "45": (6, "The Mind Robber", 5),
    "46": (6, "The Invasion", 8),
    "47": (6, "The Krotons", 4),
    "48": (6, "The Seeds of Death", 6),
    "49": (6, "The Space Pirates", 6),
    "50": (6, "The War Games", 10),
    "51": (7, "Spearhead from Space", 4),
    "52": (7, "Doctor Who and the Silurians", 7),
    "53": (7, "The Ambassadors of Death", 7),
    "54": (7, "Inferno", 7),
    "55": (8, "Terror of the Autons", 4),
    "56": (8, "The Mind of Evil", 6),
    "57": (8, "The Claws of Axos", 4),
    "58": (8, "Colony in Space", 6),
    "59": (8, "The Dmons", 5),
    "60": (9, "Day of the Daleks", 4),
    "61": (9, "The Curse of Peladon", 4),
    "62": (9, "The Sea Devils", 6),
    "63": (9, "The Mutants", 6),
    "64": (9, "The Time Monster", 6),
    "65": (10, "The Three Doctors", 4),
    "66": (10, "Carnival of Monsters", 4),
    "67": (10, "Frontier in Space", 6),
    "68": (10, "Planet of the Daleks", 6),
    "69": (10, "The Green Death", 6),
    "70": (11, "The Time Warrior", 4),
    "71": (11, "Invasion of the Dinosaurs", 6),
    "72": (11, "Death to the Daleks", 4),
    "73": (11, "The Monster of Peladon", 6),
    "74": (11, "Planet of the Spiders", 6),
    "75": (12, "Robot", 4),
    "76": (12, "The Ark in Space", 4),
    "77": (12, "The Sontaran Experiment", 2),
    "78": (12, "Genesis of the Daleks", 6),
    "79": (12, "Revenge of the Cybermen", 4),
    "80": (13, "Terror of the Zygons", 4),
    "81": (13, "Planet of Evil", 4),
    "82": (13, "Pyramids of Mars", 4),
    "83": (13, "The Android Invasion", 4),
    "84": (13, "The Brain of Morbius", 4),
    "85": (13, "The Seeds of Doom", 6),
    "86": (14, "The Masque of Mandragora", 4),
    "87": (14, "The Hand of Fear", 4),
    "88": (14, "The Deadly Assassin", 4),
    "89": (14, "The Face of Evil", 4),
    "90": (14, "The Robots of Death", 4),
    "91": (14, "The Talons of Weng-Chiang", 6),
    "92": (15, "Horror of Fang Rock", 4),
    "93": (15, "The Invisible Enemy", 4),
    "94": (15, "Image of the Fendahl", 4),
    "95": (15, "The Sun Makers", 4),
    "96": (15, "Underworld", 4),
    "97": (15, "The Invasion of Time", 6),
    "98": (16, "The Ribos Operation", 4),
    "99": (16, "The Pirate Planet", 4),
    "100": (16, "The Stones of Blood", 4),
    "101": (16, "The Androids of Tara", 4),
    "102": (16, "The Power of Kroll", 4),
    "103": (16, "The Armageddon Factor", 6),
    "104": (17, "Destiny of the Daleks", 4),
    "105": (17, "City of Death", 4),
    "106": (17, "The Creature from the Pit", 4),
    "107": (17, "Nightmare of Eden", 4),
    "108": (17, "The Horns of Nimon", 4),
    "109": (18, "The Leisure Hive", 4),
    "110": (18, "Meglos", 4),
    "111": (18, "Full Circle", 4),
    "112": (18, "State of Decay", 4),
    "113": (18, "Warriors' Gate", 4),
    "114": (18, "The Keeper of Traken", 4),
    "115": (18, "Logopolis", 4),
    "116": (19, "Castrovalva", 4),
    "117": (19, "Four to Doomsday", 4),
    "118": (19, "Kinda", 4),
    "119": (19, "The Visitation", 4),
    "120": (19, "Black Orchid", 2),
    "121": (19, "Earthshock", 4),
    "122": (19, "Time-Flight", 4),
    "123": (20, "Arc of Infinity", 4),
    "124": (20, "Snakedance", 4),
    "125": (20, "Mawdryn Undead", 4),
    "126": (20, "Terminus", 4),
    "127": (20, "Enlightenment", 4),
    "128": (20, "The King's Demons", 2),
    "130": (21, "Warriors of the Deep", 4),
    "131": (21, "The Awakening", 2),
    "132": (21, "Frontios", 4),
    "133": (21, "Resurrection of the Daleks", 2),
    "134": (21, "Planet of Fire", 4),
    "135": (21, "The Caves of Androzani", 4),
    "136": (21, "The Twin Dilemma", 4),
    "137": (22, "Attack of the Cybermen", 2),
    "138": (22, "Vengeance on Varos", 2),
    "139": (22, "The Mark of the Rani", 2),
    "140": (22, "The Two Doctors", 3),
    "141": (22, "Timelash", 2),
    "142": (22, "Revelation of the Daleks", 2),
    "143a": (23, "The Mysterious Planet", 4),
    "143b": (23, "Mindwarp", 4),
    "143c": (23, "Terror of the Vervoids", 4),
    "143d": (23, "The Ultimate Foe", 2),
    "144": (24, "Time and the Rani", 4),
    "145": (24, "Paradise Towers", 4),
    "146": (24, "Delta and the Bannermen", 3),
    "147": (24, "Dragonfire", 3),
    "148": (25, "Remembrance of the Daleks", 4),
    "149": (25, "The Happiness Patrol", 3),
    "150": (25, "Silver Nemesis", 3),
    "151": (25, "The Greatest Show in the Galaxy", 4),
    "152": (26, "Battlefield", 4),
    "153": (26, "Ghost Light", 3),
    "154": (26, "The Curse of Fenric", 4),
    "155": (26, "Survival", 3),
}
TRIAL = (23, "The Trial of a Time Lord", 14)      # Wikipedia 143a-d, Roku S144

# Stories Roku sends without a usable number, recognised by words in the description
KEYWORDS = [
    ("An Unearthly Child", ("coal hill", "cave of skulls", "tribe of gum", "firemaker")),
    ("The Keys of Marinus", ("marinus", "morphoton", "darrius", "vasor", "millennius", "sea of acid")),
    ("The Aztecs", ("aztec", "tlotoxl", "yetaxa")),
    ("The Sensorites", ("sensorite", "sense-sphere", "sense sphere", "maitland")),
    ("The Rescue", ("bennett", "lonely orphan")),
    ("The Space Museum", ("xeron", "morok", "space museum")),
    ("The Ark", ("monoid", "the ark ")),
    ("The Celestial Toymaker", ("toymaker", "trilogic")),
    ("The Gunfighters", ("tombstone", "clanton", "doc holiday", "doc holliday", "bat masterson",
                         "last chance saloon")),
    ("The Visitation", ("terileptil",)),
    ("The Awakening", ("hodcombe", "malus")),
    ("Vengeance on Varos", ("varos", "punishment dome", "zeiton")),
    ("Dragonfire", ("iceworld",)),
    ("Silver Nemesis", ("nemesis statue",)),
    ("The Greatest Show in the Galaxy", ("chief clown", "gods of ragnarok", "psychic circus")),
    ("Ghost Light", ("gabriel chase", "light and control")),
]

_PREFIX = re.compile(r"^\s*\((\d{1,2})\s*/\s*(\d{1,2})\)\s*")
_ONSCREEN = re.compile(r"^S(\d+)\s*E(\d+)", re.I)
_WORDS = {w: i for i, w in enumerate("one two three four five six seven eight nine ten eleven twelve "
                                      "thirteen fourteen".split(), 1)}
_PART_SUB = re.compile(r"^(?:(?P<story>.+?)\s*[:,-]\s*)?(?:part|episode)\s+(?P<n>\d{1,2}|[a-z]+)\s*$", re.I)


def _key(s):
    s = re.sub(r"[^a-z0-9]", "", (s or "").lower().replace("&", "and").replace("timelord", "time lord"))
    return s[3:] if s.startswith("the") else s


_BY_NAME = {_key(v[1]): v for v in STORIES.values()}
_BY_NAME[_key(TRIAL[1])] = TRIAL
for _k, _v in STORIES.items():                      # the Trial's four parts point at the whole Trial
    if _k.startswith("143"):
        _BY_NAME[_key(_v[1])] = TRIAL


def _show_and_story(title):
    """"Classic Doctor Who: Survival" -> (True, Survival); "Doctor Who" -> (True, None)."""
    head, _, rest = (title or "").partition(":")
    if _key(head) not in ("doctorwho", "classicdoctorwho"):
        return False, None
    return True, (_BY_NAME.get(_key(rest)) if rest.strip() else None)


def _story_from_number(n):
    """Wikipedia story for one of Roku's story numbers (2-157), or None."""
    if n == 144:
        return TRIAL
    if n < 2 or n == 109:                            # S01 is used for anything; 109 = Shada (never aired)
        return None
    return STORIES.get(str(n if n < 109 else n - 1))


def _keyword_story(text):
    t = (text or "").lower()
    for name, words in KEYWORDS:
        if any(w in t for w in words):
            return _BY_NAME[_key(name)]
    return None


def _offset(story):
    """Episodes of the same season before this story."""
    if story is TRIAL:
        return 0
    total = 0
    for v in STORIES.values():
        if v is story:
            return total
        if v[0] == story[0]:
            total += v[2]
    return total


def _onscreen(p):
    for en in p.findall("episode-num"):
        if en.get("system") == "onscreen" and en.text:
            m = _ONSCREEN.match(en.text.strip())
            if m:
                return int(m.group(1)), int(m.group(2))
    return None


def _set_se(p, ET, season=None, ep=None):
    old = p.findall("episode-num")
    kids = list(p)
    at = kids.index(old[0]) if old else next((i for i, c in enumerate(kids) if c.tag == "rating"), len(kids))
    for en in old:
        p.remove(en)
    if season:
        for i, (system, text) in enumerate((("xmltv_ns", f"{season - 1}.{ep - 1}."),
                                            ("onscreen", f"S{season:02d} E{ep:02d}"))):
            en = ET.Element("episode-num", {"system": system})
            en.text = text
            p.insert(at + i, en)


def fix(progs, channel_names, ET):
    """Rewrite every Doctor Who listing on the Classic Doctor Who channel (in place)."""
    rows = []                                       # [p, story, part, parts-in-desc]
    for p in progs:
        if channel_names.get(p.get("channel")) != CHANNEL:
            continue
        t = p.find("title")
        is_dw, story = _show_and_story(t.text if t is not None else "")
        if not is_dw:
            continue
        d = p.find("desc")
        desc = (d.text or "") if d is not None else ""
        m = _PREFIX.match(desc)
        if m:
            desc = d.text = desc[m.end():]
        sub = (p.findtext("sub-title") or "").strip()
        sm = _PART_SUB.match(sub)
        se = _onscreen(p)
        part = None
        if m:
            part = int(m.group(1))
        elif sm:
            v = sm.group("n").lower()
            part = int(v) if v.isdigit() else _WORDS.get(v)
        elif se:
            part = se[1]
        if story is None and sm and sm.group("story"):
            story = _BY_NAME.get(_key(sm.group("story")))
        if story is None and se:
            story = _story_from_number(se[0])
        if story is None:
            story = _keyword_story(desc)
        rows.append([p, story, part, int(m.group(2)) if m else None])

    # A part nobody could name is the next / previous part of the listing beside it
    for _ in range(6):
        for i, row in enumerate(rows):
            if row[1] or not row[2]:
                continue
            for j, step in ((i - 1, 1), (i + 1, -1)):
                if 0 <= j < len(rows) and rows[j][1] and rows[j][2] \
                        and rows[j][0].get("channel") == row[0].get("channel") \
                        and rows[j][2] + step == row[2] and 1 <= row[2] <= rows[j][1][2]:
                    row[1] = rows[j][1]
                    break

    # A story Roku shows in more parts than the broadcast is a re-edit (Vengeance on Varos
    # in 4 parts instead of 2). A wrong "(2/2)" in one description is Roku pasting another
    # story's text, so the count in descriptions alone doesn't decide it.
    reedit = {story[1] for _, story, part, _ in rows if story and part and part > story[2]}

    n = {"numbered": 0, "re-edited": 0, "unknown": 0}
    for p, story, part, _ in rows:
        p.find("title").text = TITLE
        st = p.find("sub-title")
        if st is None:
            st = ET.Element("sub-title", {"lang": "en"})
            p.insert(list(p).index(p.find("title")) + 1, st)
        if story and part:
            st.text = f"{story[1]}: Part {part}"
            if story[1] in reedit:
                _set_se(p, ET); n["re-edited"] += 1
            else:
                _set_se(p, ET, story[0], _offset(story) + part); n["numbered"] += 1
        else:
            _set_se(p, ET)
            if story:
                st.text = story[1]
            elif part:
                st.text = f"Part {part}"
            elif not (st.text or "").strip():
                p.remove(st)
            n["unknown"] += 1
    if rows:
        print("Doctor Who (1963): " + ", ".join(f"{k} {v}" for k, v in n.items()))

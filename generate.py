#!/usr/bin/env python3
"""
Whiplash + Eel EPG + M3U generator.

- Whiplash: single consolidated ErsatzTV feed (schedule.xml) with all channels
  incl. zén!th. Channels are remapped to stable local tvg-ids and copied as-is
  (proper XMLTV, no title surgery needed).
- Eel: eel.xml is title-only with wildly inconsistent episode formatting. Titles
  are parsed into <title> / <sub-title> / <episode-num> (onscreen + xmltv_ns) and
  run through a show-name rename table so IPTVBoss can format them per settings.

Outputs epg.xml (merged) and playlist.m3u. No deps beyond `requests`.
"""

import re
import os
import sys
import json
import time
import html
import difflib
import unicodedata
import requests
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

# ───────────────────────── Whiplash (single feed) ─────────────────────────
WL_URL = "https://whiplash.cc/scheds/schedule.xml"

# source ErsatzTV id -> (local tvg-id, display-name)
WL_CHANNEL_MAP = {
    "C1.1.146.ersatztv.org": ("whiplash",        "WHIPLASH"),
    "C2.1.147.ersatztv.org": ("whiplash2",       "WHIPLASH 2"),
    "C3.1.148.ersatztv.org": ("whiplashcinema",  "WHIPLASH CINEMA"),
    "C7.151.ersatztv.org":   ("whiplashatlas",   "WHIPLASH ATLAS"),
    "C3.147.ersatztv.org":   ("whiplashwindowtv","WHIPLASH WINDOW TV"),
    "C6.1.151.ersatztv.org": ("whiplashbiwi",    "BIWI"),
    "zenith":                ("whiplashzenith",  "ZÉN!TH"),
}
# Dec 2026: whiplash.cc's schedule.xml dropped the ErsatzTV ids for plain names.
# Feed id -> our source key above, plus a display-name fallback for future renames.
WL_SRC_ALIASES = {
    "whiplash": "C1.1.146.ersatztv.org", "whiplash2": "C2.1.147.ersatztv.org",
    "whiplashcinema": "C3.1.148.ersatztv.org", "atlas": "C7.151.ersatztv.org",
    "windowtv": "C3.147.ersatztv.org", "biwi": "C6.1.151.ersatztv.org",
}
WL_NAME_HINTS = [  # (words in the feed's display-name, our source key), most specific first
    ("whiplash ii", "C2.1.147.ersatztv.org"), ("whiplash 2", "C2.1.147.ersatztv.org"),
    ("cinema", "C3.1.148.ersatztv.org"), ("atlas", "C7.151.ersatztv.org"),
    ("window", "C3.147.ersatztv.org"), ("biwi", "C6.1.151.ersatztv.org"),
    ("zen", "zenith"), ("z\u00e9n", "zenith"), ("whiplash", "C1.1.146.ersatztv.org"),
]

def _wl_resolve(root):
    """feed channel id -> our source key, whatever ids the feed uses this week."""
    out = {k: k for k in WL_CHANNEL_MAP}
    out.update(WL_SRC_ALIASES)
    for c in root.findall("channel"):
        cid = c.get("id")
        if cid in out:
            continue
        name = (c.findtext("display-name") or "").lower()
        for hint, key in WL_NAME_HINTS:
            if hint in name:
                out[cid] = key
                print(f"  WHIPLASH: new feed id {cid!r} ({name}) matched by name -> {WL_CHANNEL_MAP[key][0]}")
                break
    return out

WL_LOGOS = {
    "whiplash":        "https://whiplash.cc/assets/img/channels/whiplash.png",
    "whiplash2":       "https://whiplash.cc/assets/img/channels/whiplash2.png",
    "whiplashcinema":  "https://whiplash.cc/assets/img/channels/whiplashcinema.png",
    "whiplashatlas":   "https://whiplash.cc/assets/img/channels/atlas.png",
    "whiplashwindowtv":"https://whiplash.cc/assets/img/channels/windowtv.png",
    "whiplashbiwi":    "https://whiplash.cc/assets/img/channels/biwi.png",
    "whiplashzenith":  "https://i.imgur.com/j63CKTM.png",
}
WL_STREAMS = {
    "whiplash":        "https://cdn.whiplash.cc/whiplash/index.m3u8",
    "whiplash2":       "https://cdn.whiplash.cc/whiplash-2/index.m3u8",
    "whiplashcinema":  "https://cdn.whiplash.cc/whiplash-cinema/index.m3u8",
    "whiplashatlas":   "https://cdn.whiplash.cc/whiplash-atlas/index.m3u8",
    "whiplashwindowtv":"https://cdn.whiplash.cc/whiplash-windowtv/index.m3u8",
    "whiplashbiwi":    "https://cdn.whiplash.cc/whiplash-biwi/index.m3u8",
    "whiplashzenith":  "https://cdn.whiplash.cc/whiplash-zenith/index.m3u8",
}
WL_M3U_ORDER = ["whiplash","whiplash2","whiplashatlas","whiplashcinema",
                "whiplashwindowtv","whiplashbiwi","whiplashzenith"]

# ───────────────────────────── Eel (normalized) ───────────────────────────
EEL_URL = "https://whiplash.cc/epg/eel.xml"
EEL_CHANNEL_MAP = {
    "C1.145.ersatztv.org": ("eel-channel",  "Eel Channel"),
    "C2.146.ersatztv.org": ("fizz",         "Fizz"),
    "C121.244.ersatztv.org": ("toon-diggity", "Toon Diggity"),  # feed moved it off C3.147 (now an orphan/stale id)
    "C122.245.ersatztv.org": ("toon-diggity", "Toon Diggity"),  # Nov 2026: feed moved it again (C121.244 kept in case it flips back)
}
EEL_LOGOS = {
    "eel-channel":  "https://i.imgur.com/YBZUFXs.png",
    "fizz":         "https://i.imgur.com/0z5rG3A.png",
    "toon-diggity": "https://i.imgur.com/GhzJMF9.png",
}
# The eel feed occasionally RENUMBERS a source channel id (e.g. Toon Diggity moved
# C3.147 -> C121.244, leaving C3.147 as a stale orphan). build_eel self-heals: if a
# configured id is gone from the feed, it re-finds the channel by its display-name
# (keyed on the stable tvg-id) and logs a NOTE. Extra display-name spellings the feed
# might use go here; the display-names in EEL_CHANNEL_MAP are matched automatically.
EEL_NAME_ALIASES = {
    "toon disney shuffle": "toon-diggity",
    "toon disney":         "toon-diggity",
    "toon disney shorts":  "toon-diggity",
    "cartoon shuffle":     "toon-diggity",   # Nov 2026 rebrand; our guide keeps "Toon Diggity"
    "e toons":             "toon-diggity",   # Nov 26 2026 rebrand ("122 E Toons"); guide keeps "Toon Diggity"
    "etoons":              "toon-diggity",
}
def _norm_chan_name(s):
    s = re.sub(r"^\s*\d+\s*", "", (s or "").strip())      # drop the feed's leading channel number
    return re.sub(r"[^a-z0-9]+", " ", s.lower()).strip()

# ── MistLive: copy every channel as-is, enrich only these two ──
MIST_URL = "https://api.mistlive.tv/api/xmltv.xml"
MIST_OUTPUT = "MistLive.xml"
MIST_ENRICH = {"vortex.iptv.mistlive.tv", "nfktv.iptv.mistlive.tv"}
# Show-name fixes for the enriched channels (display + metadata lookup).
MIST_RENAMES = {
    "The 70s Show":            "That '70s Show",
    "Malcom In The Middle":    "Malcolm in the Middle",
    "Genarator Rex":           "Generator Rex",
    "Courage The Cowardly Dog":"Courage the Cowardly Dog",
}

# Shows numbered ABSOLUTELY (3+ digit code = absolute ep in S01, hundreds kept)
ABSOLUTE_SHOWS = {"dragon ball", "dragon ball z"}   # "Dragon Ball Z 140" = ep 140, not S01 E40

# Show-name renames, keyed on the parsed base title (trailing "(YYYY)" kept)
RENAMES = {
    "Garfield": "Garfield and Friends",
    "DuckTales": "DuckTales (1987)",   # disambiguate from the 2017 reboot (feed = the original)
    "Batman The Animated Series": "Batman: The Animated Series",
    "Superman The Animated Series": "Superman: The Animated Series",
    "X-Men": "X-Men: The Animated Series",
    "Spider-Man": "Spider-Man: The Animated Series",
    "Eerie, Indiana - The Other Dimension": "Eerie, Indiana: The Other Dimension",
    "Sabrina TTW": "Sabrina the Teenage Witch",
    "Adventures Of Sonic The Hedgehog": "Adventures of Sonic the Hedgehog",
    "SOUTH PARK": "South Park",
    "DOUG": "Disney's Doug",
    "Sabrina The Animated Series": "Sabrina: The Animated Series",
    "Andy Milonakis Show": "The Andy Milonakis Show",
    "Secret World Of Alex Mack": "The Secret World of Alex Mack",
    "Bill Nye The Science Guy": "Bill Nye the Science Guy",
    "Homeless In Denton": "Homeless in Denton",
    "Homeless in Japan": "Homeless in Japan (2011)",
    "Homeless In Japan": "Homeless in Japan (2011)",
    "The State": "The State (1994)",
    "Beavis And Butt-Head": "Beavis and Butt-Head",   # disambiguate from the other series of the same name
    "Shin-Chan": "Crayon Shin-chan",
    "Chip n' Dale Rescue Rangers": "Chip 'n Dale Rescue Rangers",
    "Oban Star-Racers": "Ōban Star-Racers",
    "Snoppy's Getting Married, Charlie Brown": "Snoopy's Getting Married, Charlie Brown",  # feed typo
    # parked (not in current feed, kept in case the source drifts):
    "It's Always Sunny at": "It's Always Sunny in Philadelphia",
    "Batman Animated": "Batman: The Animated Series",
    "Superman Animated": "Superman: The Animated Series",
    "The Grim Adv. of Billy & Mandy": "The Grim Adventures of Billy & Mandy",
    "Eerie, Indiana: Other": "Eerie, Indiana: The Other Dimension",
    "Mighty Mouse '87": "Mighty Mouse: The New Adventures (1987)",
    "SRMTHFG!": "Super Robot Monkey Team Hyperforce Go!",
    # Toon Diggity (Cartoon Shuffle) feed spellings, Nov 2026
    "Mighty Mouse TNA": "Mighty Mouse: The New Adventures (1987)",
    "Oblongs": "The Oblongs",
    "FUNKY COPS": "Funky Cops",
    "Charlie Brown and Snoopy Show": "The Charlie Brown and Snoopy Show",
    "Ping Pong Club": "The Ping Pong Club",
    "MTV's Downtown": "Downtown (1999)",
    "Ed, Edd n Eddy's Boo Haw Haw": "Ed, Edd n Eddy's Boo Haw Haw (2005)",   # Halloween special; desc in FIXED_DESC
    "Super Milk Chan USA": "The Super Milk-Chan Show",   # TMDB/Netflix name
    "Ed, Edd n Eddy's Jingle Jingle Jangle": "Ed, Edd n Eddy's Jingle Jingle Jangle (2004)",   # Christmas special; desc in FIXED_DESC
    "The Tick": "The Tick (1994)",                        # Fizz/Toon Diggity air the 1994 cartoon (3x10 exists only there),
                                                          # not the 2016 live-action TMDB's plain search returns
    "Lupin The Third Part II": "Lupin the Third Part II",
    "Gay Pur-ee": "Gay Purr-ee",                          # real title (feed misspells it; TMDB match)
    "Free for All": "Free for All (2003)",                # Showtime series; year disambiguates lookups
    "1000 Ways To Die": "1000 Ways to Die",
    "D'Isigny Cartoons": "Disney Cartoons",               # Fizz feed's garbled spelling -> existing blurb
    "Tenchi Muyo! Mihoshi Special": "Tenchi Muyo!: Galaxy Police Mihoshi Space Adventure (1994)",  # feed "T107b ..."
}

# Fuzzy renames: (pattern, canonical) applied when the exact table misses.
# Catches truncated / variant titles, e.g. a bare "It's Always Sunny".
REGEX_RENAMES = [
    (re.compile(r"^Bad Religion:?\s+Live at (?:the )?Country Club(?: \(1991\))?$", re.I),
     "Bad Religion: Live at the Country Club (1991)"),
    (re.compile(r"^Bad Religion:?\s+Live at the Palladium$", re.I),
     "Bad Religion: Live at the Palladium (2006)"),
    (re.compile(r"^Dead Kennedys:?\s+Live at (?:the )?Wust Radio Music Hall$", re.I),
     "Dead Kennedys: Live at Wust Radio Music Hall (1985)"),
    (re.compile(r"^It[\u2019']?s\s+Always\s+Sunny\b.*$", re.I),
     "It's Always Sunny in Philadelphia"),    # Toon Diggity one-off: Mickey's birthday (Nov 18) themed Afternoon Shuffle
    (re.compile(r"^Afternoon Shuffle:\s*Mickey[\u2019']?s Birthday(?: Party)?$", re.I),
     "Mickey's Birthday Party (1942)"),
]

# Fixed descriptions for block/filler programmes with no episode data (keyed by title).
_FIZZ_MIX_DESC = ("Classic cartoons like Looney Tunes, Tom and Jerry, Woody Woodpecker, "
                  "Droopy, Hubley Studio, NFB Canada and Zagreb Film animated shorts plus some "
                  "pop and rock music videos.")
_LATE_NIGHT_MIX_DESC = ("Your hand-picked midnight refill of Walt Disney Cartoon Classics, Looney Tunes, "
                        "Tom and Jerry, Woody Woodpecker, Droopy, and animated shorts from Hubley Studio, NFB Canada and "
                        "Zagreb Film, with pop and rock music videos fizzing away while the "
                        "rest of the world sleeps.")
_TOON_DISNEY_DESC = "Timeless theatrical animated shorts from Disney's golden age."
# Typos in looked-up descriptions (TMDB/IMDb text, cached in desc_cache.json), fixed when written
DESC_TYPOS = {
    "from a sority to": "from a sorority to",                      # 3-South S01 E11 (source)
    "Joe gets jeolous": "Joe gets jealous",                        # 3-South S01 E11
    "Del loose all their money": "Del lose all their money",       # 3-South S01 E12
    "in piece and quiet": "in peace and quiet",                    # 3-South S01 E12
    "A Nobel prize winner come to": "A Nobel Prize winner comes to",   # 3-South S01 E13
    "but looses his wallet": "but loses his wallet",               # 3-South S01 E13
    "being a nobel prize winner": "being a Nobel Prize winner",    # 3-South S01 E13
    "Tired of anmated cat": "Tired of animated cat",               # Garfield (old IMDb text, kept in case it returns)
    "gets seperated": "gets separated",                            # Eek! The Cat "HallowEek"
    "got seperated": "got separated",                              # Eek! The Cat "HallowEek"
    "get it to it's destination": "get it to its destination",     # Eek! The Cat "It's a Wonderful Nine Lives"
    "back to the 1960's": "back to the 1960s",                     # Sabrina S02 E08
    "joumey": "journey",          # The Adam and Joe Show S01 E02 (TMDB)
    "Seinfeld - Ace And Main Man": "Seinfeld - Ace and Main Man",   # In Living Color S05 E01
    "to to an antique": "to an antique",                           # Dragon Ball S01 E30 (IMDb)
    "Vera De Milo": "Vera DeMilo",                                  # In Living Color (feed spells it both ways)
    "What If Barbra Streisand was Black?": "What If Barbra Streisand Was Black?",   # In Living Color S04 E24
    '"Inside the Actors Studio, leading': '"Inside the Actors Studio," leading',     # The Ricky Gervais Show S01 E12
    "stinking out an entire village. Jack slays": "stinking out an entire village, Jack slays",   # Samurai Jack XXI
    "to cure to source of": "to cure the source of",                                 # Samurai Jack XXI
}

FIXED_DESC = {
    "Lupin III: The Mystery of Mamo (1978)": ("While attempting to win the affections of a beautiful "
        "rival, a master thief risks death to learn the secret intentions of a wealthy and seemingly immortal, "
        "but certainly ruthless, recluse."),                                      # IMDb; title as TMDB
    "Suicidal Tendencies at Orange County Speedway (1994)": ("Suicidal Tendencies tear through a support slot on "
        "Metallica's Shit Hits the Sheds tour at the Orange County Fair Speedway in Middletown, New York, on "
        "June 17, 1994."),                                                        # written for us (no source synopsis)
    "Ed, Edd n Eddy's Boo Haw Haw (2005)": "The Eds trick-or-treat on Halloween.",
    "Ed, Edd n Eddy's Jingle Jingle Jangle (2004)": ("Sick of getting lousy presents, Eddy schemes to get himself "
        "adopted by one of the cul-de-sac kids so he can cash in on their Christmas gifts. Edd and Ed set out to "
        "show him what Christmas is really about, while the Kanker sisters follow a mysterious star."),
    "Minor Threat: Live at the 9:30 Club (1983)": ("Washington, D.C. hardcore pioneers Minor Threat play one of "
        "their last hometown shows, filmed at the 9:30 Club on June 23, 1983, a few months after the release of "
        "Out of Step."),
    "Robot Carnival (1987)": ("An anthology of robot-themed animated shorts from some of Japan's top animators of "
                              "the 1980s, including Katsuhiro Otomo, Koji Morimoto and Takashi Nakamura, each one a "
                              "different take, from slapstick and romance to epic battles."),
    "The Sex Pistols at Winterland (1978)": ("The Sex Pistols' last show of the original era, filmed on January "
                              "14, 1978, before a sold-out crowd at San Francisco's Winterland Ballroom at the end of "
                              "their only U.S. tour. Johnny Rotten closes the chaotic night with the infamous sign-off: "
                              "\"Ever get the feeling you've been cheated?\""),
    "It's Spring Training, Charlie Brown (1992)": ("Charlie Brown kicks off spring training while there's still "
                              "snow on the ground. The local hardware store agrees to sponsor the struggling team "
                              "with new uniforms, but only if they win their first game, and Frieda's little "
                              "brother Leland may be the key to victory."),
    "Black Flag: Live at The Stone (1984)": ("Hardcore punk pioneers Black Flag tear through a blistering set "
                              "at The Stone in San Francisco, California, captured live in 1984 with Henry Rollins "
                              "on vocals."),
    "The Tale of the Fox (1937)": ("Ladislas and Irène Starevich's stop-motion fable, based on the medieval tales "
                              "of Reynard the Fox. When the cunning Renard's endless tricks on his fellow animals bring "
                              "a flood of complaints, King Noble the Lion summons him to court, but the fox has a few "
                              "more schemes up his sleeve."),
    "World Shut Your Mouth": ("Dom Joly takes the format that made him famous with Trigger Happy TV and goes "
                              "global! In his hilarious new series, Dom embarks on an adventure that takes him to "
                              "the Taj Mahal, the Great Wall of China, the Pyramids, the Grand Canyon, "
                              "Newfoundland... no one is safe."),
    "The Clash: Live in Tokyo (1982)": ("In late January and early February of 1982 the Clash played eight "
                              "shows in Japan. The band was embarking on a month-long tour of the Far East that, as "
                              "fate would have it, would be the last tour with their classic lineup. When it was over, "
                              "drummer Topper Headon was kicked out because of his disruptive drug habit, and the band "
                              "would never be the same. In this video we roll back the clock to see and hear the Clash "
                              "in the twilight of their heyday."),
    # our own write-ups (same text on CN Classic + Jpuffle5 in DyrecTV boom_enrich.py)
    "Tom and Jerry": "Tom the cat and Jerry the mouse are frenemies whose small squabbles spiral into "
                     "traps, crashes and all-out cartoon mayhem. Sometimes they team up against a common "
                     "enemy; other times one of them sides with the enemy against the other.",
    "Dexter's Laboratory": "Dexter, a boy-genius with a secret laboratory, constantly battles his sister "
                           "Dee Dee, who always gains access despite his best efforts to keep her out, as well "
                           "as his arch-rival and neighbor, Mandark.",
    "The Jetsons": "Meet George Jetson and his quirky family: wife Jane, son Elroy and daughter Judy. "
                   "Living in the automated, push-button world of the future hasn't made life any easier "
                   "for the harried husband and father, who gets into one comical misadventure after another!",
    "Classic Wrestling":  "Old-school grappling, larger-than-life legends and matches from wrestling's "
                          "golden era when every week felt like a pay-per-view.",   # Eel Channel block
    "Late Night Mix":     _LATE_NIGHT_MIX_DESC,
    "Evening Mix":        _FIZZ_MIX_DESC,
    "Toon Disney Shorts": _TOON_DISNEY_DESC,   # parked: old feed title for the block
    "Disney Cartoons":    _TOON_DISNEY_DESC,   # feed renamed "Toon Disney Cartoons/Shorts" -> "Disney Cartoons"
    "You're on Nickelodeon, Charlie Brown":
        "The animated adventures of Charlie Brown, Snoopy and the rest of the Peanuts gang.",
    "Disney Channel Original Movie":
        "A made-for-TV Disney Channel Original Movie, spanning teen comedies, musicals, fantasy and adventure.",
    "Spider-Man: The Animated Series":
        "When college student, Peter Parker, is bitten by a genetically altered spider, he "
        "gains Spider-like powers and must use his gifts to fight crime in New York City as "
        "the superhero, Spider-Man, whilst trying to have a normal personal life.",
    "AfterToon Movie":
        "An afternoon feature presentation, a family or animated film capping off the cartoon lineup.",
    "Saturday Night Movie":
        "A Saturday night feature presentation, a family film to round out the night.",
    "Sunday Night Movie":
        "A Sunday night feature presentation, a family film to close out the weekend.",
    "Cartoon Theater":
        "Feature-length animated movies, theatrical releases, and television specials "
        "distributed by Hanna-Barbera Studios, Warner Bros., Disney, 20th Century Fox, "
        "Universal, Columbia, Paramount, DreamWorks, and MGM.",
    "Adult Halloween Special":
        "The spooky stuff they aired after the kids went to bed."
        "\n\n"
        "Lights off, zero supervision.",
    "Retro Blast Halloween":
        "Enjoy classic Halloween specials and movies including Scooby-Doo, Courage the "
        "Cowardly Dog, The Simpsons, The Grim Adventures of Billy & Mandy, Hocus Pocus (1993), "
        "Halloweentown (1998), Nightmare Before Christmas (1993), and the original 1978 Halloween.",
    "Fridays Halloween":
        "Get ready for a spooky Friday night of classic chills and weird thrills. Retro Blast "
        "brings back the eeriest animation from the vault.",
    "Horror Movie":
        "Close the weekend with a scream. A classic horror movie, served late and uncut. "
        "\n\n"
        "Tune in if you dare.",
    "Saturday Late Night Movie":
        "Unwind your weekend the right way with the Saturday Late Night Movie, a nostalgic "
        "television sanctuary dedicated to the night owls, animation enthusiasts, and "
        "insomniacs. Broadcasting directly from the deep archives of the Cartoon Network and "
        "Adult Swim Universes, this retro block strips away the standard daytime schedule to "
        "showcase full-length animated features that are a little darker, a little weirder, "
        "and entirely captivating.",
    # ── Fizz blocks ──
    "Fizz Cartoons":
        "Vintage fizz from the golden age of animation: Tom and Jerry, Looney Tunes, MGM shorts, Walter Lantz "
        "Cartunes and Fleischer classics, mixed with international gems from the NFB/ONF, "
        "Zagreb Film and beyond.",
    "Fizz Vidz":
        "Three decades of rock and pop on tap, with music videos from the 80s to the 00s, "
        "fizzing you through the small hours.",
    # ── Toon Diggity (Cartoon Shuffle) shorts blocks ──
    "Secret Stash":                           # feed title kept (~5:20-6 AM ET)
        "The dark corner of the animation shelf. Magnus Carlsson's Robin, Joe Cartoon's "
        "Flash-era weirdness, trippy experiments and surreal shorts, all handpicked for the "
        "hours nobody's watching."
        "\n\n"
        "Don't tell the kids.",
    "Breakfast Shorts":                       # feed: "Morning Shuffle" (9-10 AM ET, Nov 27 2026)
        "Pour the cereal, the projector's already running."
        "\n\n"
        "Disney Cartoons, Tom and Jerry, Bugs Bunny and the Looney Tunes gang, MGM and UPA shorts, "
        "with Terrytoons, George Pal's Puppetoons and Zagreb Film rolling out of the vault."
        "\n\n"
        "Spoon in one hand, remote in the other.",
    "Technicolor Toybox":                     # feed: "Late Morning Shuffle" (~10:30 AM-noon ET)
        "The late-morning matinee, served in Technicolor."
        "\n\n"
        "Disney's timeless classics, Looney Tunes in full Merrie Melodies swing and Puppetoons "
        "built one carved figure at a time, all shuffled in with Woody Woodpecker, Droopy and "
        "whatever else tumbles out."
        "\n\n"
        "Everything back in the box by noon.",
    # ── Toon Diggity (eToons) studio segments, Nov 26 2026 grid ──
    "Terrytoons":                             # feed: "Terry Toons" (~6 AM ET)
        "Sign-on, straight out of New Rochelle."
        "\n\n"
        "Paul Terry's barnyard opens the day: Farmer Al Falfa, Gandy Goose and Sourpuss, Kiko the "
        "Kangaroo, Puddy the Pup, those magpie troublemakers Heckle and Jeckle, and a pint-sized "
        "Mighty Mouse flying in before the coffee's done."
        "\n\n"
        "First reel of the morning.",
    "Columbia Cavalcade":                     # ~6:30 AM ET
        "Columbia's cartoon cabinet swings open."
        "\n\n"
        "Charles Mintz's Krazy Kat and Scrappy, the Technicolor Color Rhapsodies, The Fox and the "
        "Crow trading wisecracks, and UPA's Jolly Frolics with Gerald McBoing-Boing and a nearsighted "
        "Mr. Magoo squinting his way through it all."
        "\n\n"
        "The lady with the torch says good morning.",
    "Universal Union":                        # ~7 AM ET
        "Rise and peck."
        "\n\n"
        "Woody Woodpecker leads the morning crew with Andy Panda, Chilly Willy, Homer Pigeon, "
        "Inspector Willoughby and Oswald the Lucky Rabbit, plus Cartune Classics and Oscar-nominated "
        "shorts from the Lantz studio."
        "\n\n"
        "The union never strikes.",
    "Paramount Potluck":                      # ~8 AM ET
        "Paramount's cooking!"
        "\n\n"
        "Felix the Cat from the silent days, Fleischer's Koko the Clown, Betty Boop, Popeye and "
        "Superman, Famous Studios' Casper, Little Audrey, Little Lulu, Baby Huey and Herman and "
        "Katnip, plus George Pal's Puppetoons."
        "\n\n"
        "Come hungry, leave laughing.",
    "MGM Gems":                               # ~12:10 PM ET
        "Lunch break at the studio with the roaring lion."
        "\n\n"
        "Hanna and Barbera's Tom and Jerry, Tex Avery's Droopy and Screwy Squirrel, Barney Bear, "
        "Spike and Tyke, George and Junior, The Captain and the Kids, plus Harman-Ising's Happy "
        "Harmonies and Bosko, and Ub Iwerks' Flip the Frog and Willie Whopper."
        "\n\n"
        "Gems, every one.",
    "Merrie Melodies Matinee":                # feed: "Looney Tunes" (~1:10 PM ET)
        "One hour of the funniest cartoons ever made. Argue with us later."
        "\n\n"
        "Bugs Bunny, Daffy Duck, Porky Pig, Elmer Fudd, Sylvester, Tweety, Yosemite Sam, Speedy "
        "Gonzales, Marvin the Martian, the Tasmanian Devil, and the Road Runner leaving Wile E. "
        "Coyote in the dust."
        "\n\n"
        "Beep beep.",
    "A Charlie Brown Thanksgiving (1973)":    # IMDb synopsis (in case the feed sends it)
        "Peppermint Patty invites herself and her friends over to Charlie Brown's for Thanksgiving, "
        "and with Linus, Snoopy, and Woodstock, he attempts to throw together a Thanksgiving dinner.",
    "Tenchi Muyo!: Galaxy Police Mihoshi Space Adventure (1994)":
        "A side story about Mihoshi's life as a Galaxy Police Officer. Mihoshi introduces her partner, "
        "Kiyone, an up-and-coming officer who believes that having Mihoshi as her partner could be the "
        "end of her career, and explains how they solved the case of the Missing Super Energy.",
    "Starcade":                               # Taqi's text; show-level only (no sub-title, no S/E)
        "Contestants answer questions about video games and then play featured arcade games in order "
        "to earn enough points to beat the opponents.",
    "Looney Tunes":                           # Fizz late-night block (~11:05 PM ET); Toon Diggity's is renamed
        "A fizzy nightcap from the Warner Bros. cellar."
        "\n\n"
        "Starring Bugs Bunny, Daffy Duck, Porky Pig, Elmer Fudd, Yosemite Sam, Sylvester and Tweety, "
        "Foghorn Leghorn, Wile E. Coyote and the Road Runner in full Technicolor chaos."
        "\n\n"
        "Stay up, it's worth it.",
    "Afternoon Shuffle":
        "An after-school reel of theatrical shorts: Tom and Jerry, Looney Tunes, Tex Avery, Walter Lantz "
        "Cartunes and Fleischer classics, cut with international gems from NFB/ONF Canada and Zagreb Film."
        "\n\n"
        "Homework can wait.",                 # Dec 2026: off the grid (replaced by Evening Shuffle); kept in case it returns
    "Streetlight Shorts":                     # feed: "Evening Shuffle", Toon Diggity 6:30-7:30 PM ET (Dec 7 2026 grid)
        "Last call before the night crew clocks in."
        "\n\n"
        "An hour of classic cartoon shorts pulled at random: studio greats, forgotten treasures and a few "
        "strays that wandered in from faraway places."
        "\n\n"
        "No requests.",
    # ── one-off specials ──
    "Bad Religion: Live at the Country Club (1991)":                              # Taqi's text
        "Bad Religion's Live at Country Club (1991) captures the punk band performing on May 24, 1991, "
        "at the Country Club in Reseda, California. Circulating as archival concert footage — including "
        "camera recordings paired with soundboard audio — the show highlights the band's intense, "
        "chaotic energy and deep catalog during the Against the Grain era.",
    "Cannibal! The Musical (1993)":                                               # IMDb
        "The sole survivor of an ill-fated mining expedition tells how his taste for gold was "
        "replaced by that of human flesh.",
    "Bad Religion: Live at the Palladium (2006)":
        "Live at the Palladium is a live concert DVD by the punk band Bad Religion, released in "
        "March 2006. It features footage from two nights at the Palladium in Hollywood, "
        "California, on November 21 and 22, 2004.",
    "Dead Kennedys: Live at Wust Radio Music Hall (1985)":
        "Dead Kennedys perform live at Wust Radio Music Hall in Washington, D.C., on November 18, "
        "1985. Lead singer Jello Biafra delivers a politically charged speech criticizing 'phony "
        "patriotic pigs' and 'Nazi rednecks' before the band begins a high-energy punk rock "
        "performance.",
    "Mickey's Birthday Party (1942)":         # feed: "Afternoon Shuffle: Mickey's Birthday"
        "The gang throws Mickey a surprise birthday party; his present is an electric organ, which "
        "Minnie plays while Mickey does a jazzy dance. Goofy bakes the cake, but keeps having trouble "
        "with it falling. The gang does a conga line to a Latin tune.",
    # ── Toon Diggity films (feed: "Lupin III" + sub-title film; joined to one title) ──
    "Lupin III: The Legend of the Gold of Babylon (1985)":
        "In New York, ancient tablets point to the lost gold of Babylon. Lupin races two rival crime "
        "families, Zenigata's new all-female police squad and a mysterious old woman named Rosetta to "
        "find the treasure, while Halley's Comet holds the key to its secret.",
    "Lupin III: The Fuma Conspiracy (1987)":
        "Goemon's wedding to Murasaki is crashed by the Fuma ninja clan, who kidnap the bride and "
        "demand her family's ancient treasure as ransom. Lupin, Jigen and Fujiko join Goemon to rescue "
        "her and beat the Fuma to the treasure, with Zenigata hot on their trail.",
    # ── shows the metadata lookups can't describe ──
    "Homeless in Japan (2011)":
        "From camping out in the park, to capsule hotels and cyber cafes, we dive into the weird "
        "and wonderful world of the homeless in Japan.",
    "Crapston Villas":                        # Channel 4 show blurb (fallback for unlisted episodes)
        "This animated soap opens up the glamorous world of Crapston Villas. We see the hilarious antics "
        "of the inhabitants of this much sought-after residential property.",
    "Crayon Shin-chan":                       # fallback for episodes not in fizz_guide.json (Vitello dub)
        "Five-year-old Shinnosuke \"Shin-chan\" Nohara turns everyday life in Kasukabe, Japan, into chaos. "
        "Armed with blunt remarks, absurd logic and endless cheek, he drives his parents, teachers and "
        "neighbors up the wall, but there's always room for a warm moment with his family and friends.",
    "Nickelodeon GUTS":                       # IMDb show blurb
        "Three kids donning the different colors blue, red, and purple compete in relatively "
        "cool-looking olympic-style games to achieve as many points as they can.",
    "Homeless in Denton":
        "A local documentary-style comedy series that follows two \"homeless\" guys wandering "
        "around Denton, Texas.",
    "Dude, What Would Happen":                # fallback for episodes not in fizz_guide.json
        "Three teens, C.J., Jackson and Ali, wonder what would happen if some wild event, scheme "
        "or experiment were to occur, then set out to create it themselves, consulting experts "
        "when needed.",
    # ── Eel Channel blocks (blank lines between paragraphs render as line breaks) ──
    "The Late Shift":
        "The office's shuttered, the takeout's gone cold, and the tubes are still warm. "
        "The Late Shift is the Eel Channel after dark."
        "\n\n"
        "Insomniac cartoons, vintage grapplers, music videos warped off a third-gen tape, "
        "and static-soaked oddities out of the archive at 4 AM, all buzzing at a cozy 502p."
        "\n\n"
        "Don't adjust your set; that hum is on purpose.",
    "The Break Room":
        "Your midday jolt, no talk, no ads."
        "\n\n"
        "Back-to-back music videos: fresh, forgotten, and gloriously scuffed — enough to "
        "carry you clean through to clock-out."
        "\n\n"
        "Pull up a folding chair.",
    "The Desk Jockey":                      # feed: "Morning Videos" (~11 AM)
        "Badge on, inbox filling, the copier warming up somewhere down the hall."
        "\n\n"
        "A wake-up reel of music videos: chart hits, cult cuts and VHS-worn favorites you "
        "swore you'd forgotten."
        "\n\n"
        "Look busy.",
    "Nightwave":                              # feed "Music Videos" outside daytime; back Dec 2026 at ~5:10-6 AM ET
        "The city's asleep and the signal goes molten."
        "\n\n"
        "A neon loop of music videos: new drops, deep cuts, and signal-bent classics bleeding "
        "one into the next, strobing through the dark like a jukebox nobody can unplug."
        "\n\n"
        "Lights low, voltage high.",
}

# The feed's "Digimon NxMM": season N is a whole series -> its own title, numbered S01 (TMDB as source)
DIGIMON_SERIES = {
    1: "Digimon Adventure",            2: "Digimon Adventure 02",     3: "Digimon Tamers",
    4: "Digimon Frontier",             5: "Digimon Data Squad",       6: "Digimon Fusion",   # Fusion: S01 + S02
    7: "Digimon Universe: App Monsters", 8: "Digimon Adventure (2020)", 9: "Digimon Ghost Game",
    10: "Digimon Beatbreak",
}
SPLIT_BY_TMDB_SEASONS = {"Digimon Fusion"}     # feed numbers it straight through; TMDB has 2 seasons

# TMDB search hints where a plain title search would hit the wrong series: title -> (query, first-air year)
TMDB_QUERY = {}

# Shows TMDB files as seasons of another series: display title -> (lookup title, lookup season)
LOOKUP_AS = {
    "Digimon Adventure":    ("Digimon: Digital Monsters", 1),     # TMDB 31654, season 1
    "Digimon Adventure 02": ("Digimon: Digital Monsters", 2),     # TMDB 31654, season 2
}

# Digimon Adventure 02 synopses from IMDb (keyed on episode, S01 = TMDB 31654 season 2).
# Names still come from TMDB (IMDb only has the Japanese titles); TMDB's own S2 synopses are scrambled.
AD02_SYNOPSES = {
    1: 'The digital adventure continues as three new DigiDestined (Davis, Yolei, and Cody), receive their digivices and Davis meets Veemon, his partner. Veemon armor digivolves into Flamedramon to fight off a Monochromon being controlled by the evil Digimon Emperor.',
    2: 'Cody, Yolei, Davis, T.K, Kari, Izzy and Sora go to the Digital World. Yolei and Cody get their partners (Hawkmon and Armadillomon). Davis and Veemon get captured by the Digimon Emperor, and the others must save him.',
    3: 'The group travels once again to the Digital World only to be attacked by the Digimon Emperor. As they hide from him, T.K. and Kari discover their own Digi-Eggs, which allow Gatomon and Patamon to armor digivolve into Nefertimon and Pegasusmon.',
    4: 'Gabumon is captured after causing an uprising in a Gazimon village. He escapes and gets badly beaten up. Matt and the rest of the new DigiDestined go to the digital world to save him.',
    5: 'Gomamon is injured and left for dead by the Digimon Emperor. Joe goes with the new DigiDestined to save him. But soon after they come into the digital world, Cody gets hurt, and Joe stays to help him.',
    6: "Mimi and the new DigiDestined have a picnic in the Digital World. But Mimi falls into a hole and, along with Yolei, is separated from the rest of the DigiDestined. They meet Palmon, but are then attacked by the Roachmon brothers, Gekomon and Otamamon, who are under the Digimon Emperor's control.",
    7: "After trying to destroy a control spire located in a city, Kari is separated from the rest of the group. Davis and T.K. return to rescue her. Kari eventually manages to free Andromon from the dark ring's control.",
    8: "Davis' soccer team is playing against genius Ken Ichijouji's team. The DigiDestined later find out that he actually is the Digimon Emperor.",
    9: 'Ken runs away from home, preferring to remain in the Digital World instead. He captures Agumon, and forces him to dark digivolve, resulting in the uncontrollable SkullGreymon.',
    10: 'Ken, angry at his inability to control SkullGreymon, works on his Dark Ring. Wormmon, in the hope that Ken might use him in his experiments, frees Agumon. However, as he reunites with Tai, Ken captures him with his new Dark Spiral, and makes him dark digivolve into MetalGreymon and attack the DigiDestined.',
    11: "Just after finding a new Digi-Egg, the DigiDestined are attacked by Flymon and MetalGreymon, under the control of the Emperor's improved Dark Spiral. Davis eventually manage to activate the egg (after confirming his friendship to Veemon). Veemon armor digivolves to Raidramon and destroys the spiral.",
    12: 'Biyomon goes missing and the teams ends up in a town straight out of a cowboy film. Starmon, under the control of Ken, puts the DigiDestined in jail, where they find the captured rookie. The girls of the group are promptly freed by Deputymon to go and play cards with him. Soon after, though, the boys manage to break out and destroy the Control Spire.',
    13: 'Kari is dragged into a world that is neither the real world nor the Digital World. T.K., Gatomon, and Patamon follow her, and together they are able to defeat Airdramon and destroy the Control Spire. However, the Digimon that brought Kari into their world warn her that their master will later come for her.',
    14: 'The new DigiDestined eat at a diner. The owner of the shop, Digitamamon, becomes angry because they do not have any money. Michael and Mimi come into the diner and pay the bill. Later, Digitamamon ends up controlled by a Dark Spiral and hurts Mimi. Yolei activates the Digi-Egg of Sincerity (after finally giving Digitamamon the benefit of the doubt and promising to be sincere) to free the ultimate-level.',
    15: "The DigiDestined find themselves in a town reminiscent of ancient Japan, and the experience wouldn't be complete without a ninja showdown.",   # IMDb had a Pokémon synopsis here; Digimon Wiki
    16: "A MegaSeadramon gets the DigiDestined stuck under an oil platform. Cody admits to being afraid of water, so the others force Cody to get help to overcome his fear. He finds Joe, and they come back to save the rest of the group, who found the Digi-Egg of Reliability, Cody's second Digi-Egg. Cody can't accept the egg because he lied to his grandfather. But thanks to a pep talk from Joe about some lies that can be helpful, Cody overcomes his self doubt and ends up using the Egg. At the end, Submarimon gives Cody a tour of the sea.",
    17: 'Both the old and new DigiDestined gather to celebrate the anniversary of the day they first went to the Digital World, but the TV Network has problems with their cameras and claim there is a ghost haunting the TV System. All the DigiDestined discover the ghost is really Wizardmon. Wizardmon tells them a cryptic message before vanishing.',
    18: "The DigiDestined decide to remain in the Digital World until they locate Ken's base, with Tai, Matt, and Izzy on a camping trip with Matt's dad as a cover story for their trip. Yolei's recklessness causes Hawkmon to be hurt. Kari and Gatomon stay behind with her. Meanwhile, Ken works on creating a digimon named Kimeramon.",
    19: "All of the new DigiDestined (except Davis, who can't fly to the location) sneak into Ken's base. Ken goes into the Dark Whirlpool, even through Wormmon told him not to. Devimon comes out, and T.K. gets mad because of what he did to Patamon long ago and fights Ken. When Ken escapes T.K., he releases Kimeramon on the DigiDestined, and they must flee.",
    20: 'Kimeramon soundly defeats the DigiDestined. Wormmon leads Davis and Veemon to the power source of the base. It turns out to be a golden Digi-egg, which Davis uses to golden armor digivolve Veemon to Magnamon.',
    21: "Kimeramon and Magnamon fight. Ken's base explodes, and Wormmon gives all the power he has to help Magnamon defeat Kimeramon. Kimeramon dies, and Ken gets upset because Wormmon is dead like his older brother, Sam. Davis finds the Crest of Kindness on the ground and gives it to Ken.",
    22: "Davis, in an effort to catch Kari's attention, wants Veemon to evolve like Patamon. His effort only manages to anger a Tortomon that chases them across the land. Veemon digivolves to ExVeemon to fight him off.",
    23: 'Ken reminisces about his brother Sam, his digivice, an e-mail he got, and when he first went into the Digital World (despite his temporary amnesia in the real world). He goes looking for Wormmon, and finds his baby form, Leafmon, in Primary Village.',
    24: "Davis, Kari, and T.K. find that their Digimon can't Digivolve. Cody is attacked by Thundermon, leading to Armadillomon's unexpected digivolution into Ankylomon. Ken sees a strange woman in his room that won't tell him her name. When a mysterious digimon who is Stingmon, Wormmon's evolved form destroys Thundermon, it leads the DigiDestined to question Ken's behavior.",
    25: "The strange woman changes control spires into digimon. She turns one into a Golemon who tries to destroy a dam where Mimi and Palmon are. The DigiDestined cannot destroy Golemon and are forced to get Ken and Stingmon's help to destroy Golemon. Once Palmon wakes up and reveals that Golemon is a fake digimon, which is deduced as the reason behind Ken's actions, Yolei is able to get Hawkmon to digivolve into Aquilamon and helps destroy Golemon.",
    26: "The DigiDestined see that Ken's base is about to explode. Okuwamon, a digimon made from control spires, attacks the DigiDestined. Ken comes, and Davis talks about friendship. Suddenly, Stingmon and ExVeemon DNA-digivolve to Paildramon.",
    27: "The DigiDestined encounter a new type of digivolution when two Digimon become one, and as always, Izzy is ready to explain. Though first, the group must deal with the time bomb that is Ken's old base.",   # IMDb repeated E26 here; Digimon Wiki
    28: 'The DigiDestined arrive at the giant Giga House, where Arukenimon lies in wait. As they draw closer to her, the group is attacked by different kinds of insect digimon. When they find the spider woman, however, she uses her flute to take control of Stingmon and Digmon as well.',
    29: "Yolei creates a counter to Arukenimon's music. She transforms into a Digimon and a fight breaks. As the gang is about to defeat her, another digimon, Mummymon, sweeps in to save her.",
    30: 'Mummymon and Arukenimon combine a hundred control spires to create BlackWarGreymon. BlackWarGreymon trashes the DigiDestined, and leaves Mummymon and Arukenimon, searching a meaning for his life.',
    31: "While searching for Gatomon's tail ring, Yolei, Kari, Ken, and their Digimon stumble into the Dark Ocean. When they are attacked by Blossomon, another of Arukenimon's creations, Gatomon and Aquilamon DNA digivolve into Silphymon (only after Yolei slaps Kari in the face, something Kari did earlier in the episode).",
    32: 'BlackWarGreymon has a discussion about life with Agumon. Arukenimon and Mummymon turn their attention to the fabled Destiny Stone, destroying one and somehow causing BlackWarGreymon great pain in the process.',
    33: 'Yolei, while on a school trip, encounters BlackWarGreymon and several other digimon in the real world after the mega just destroyed a second Destiny Stone. Ken brings her Poromon, who helps her to combat the digimon until they are suddenly brought back to the Digital World.',
    34: "When BlackWarGreymon destroy the third stone, a digimon briefly appears and BlackWarGreymon becomes convinced that this is his worthy opponent. At the next site, despite Angemon digivolving to MagnaAngemon after he touches the Stone, the Destined lose the battle. Gabumon tells the children about Agumon's discussion with their foe.",
    35: 'Cody, worried about T.K., goes to see Matt, who tells him about how T.K. still carries the scars from the battle against Devimon. BlackWarGreymon destroys one of the final two destiny stones.',
    36: 'The DigiDestined head out to eat at another Digitamamon restaurant. Arukenimon and Mummymon are already there, badgering the digimon to tell them what his soup recipe is. When he refuses, they look for themselves, and discover the final destiny stone in the soup springs. When BlackWarGreymon shows up, Angemon and Ankylomon DNA digivolve into Shakkoumon, and the episode ends.',
    37: 'While the DNA digivolved digimon hold off BlackWarGreymon, Davis gets the idea of moving the last Destiny Stone with the D3s. Instead of moving it, this summons Azulongmon, the digimon that appeared as earlier destiny stones were destroyed. BlackWarGreymon attacks Azulongmon but quickly is shoved off and leaves after learning what his purpose is. After explaining many such things as the true purpose of the control spires and armor digivolving, Azulongmon warns the group about their true enemy, the one controlling Arukenimon and Mummymon. Davis sees a control spire in the real world.',
    38: 'As Christmas approaches, the DigiDestined take on a festive mood. Ken goes so far as to throw a party (the first time he was truly happy in a long time). The younger group brings the digimon partners of the original DigiDestined into the real world. However, their holiday cheer ends when control spires and rampaging digimon appear worldwide.',
    39: "The DigiDestined receive one of Azulongmon's Digicores, which results in Paildramon mega digivolving into Imperialdramon Dragon Mode, who helps them to join the other DigiDestined worldwide. It also restores the original 8's ability to go to ultimate level.",
    40: 'The Japanese DigiDestined split up. Mimi and Davis team up with the American DigiDestined, while Kari and Izzy go to help those in Asia.',
    41: "In Australia, Cody and Joe meet with Derek to fight marine Digimon. In Paris, T.K. and Tai receive help from T.K.'s grandfather to save a French DigiDestined held in Versailles.",
    42: 'Ken and Matt help out the a Mexican DigiDestined, while Sora and Yolei helped those in Russia and Siberia. They all return back to Japan, just in time for Christmas. However, Arukenimon is still up to something.',
    43: "A new enemy, Daemon, appears, along with his followers. With the aid of Azulongmon's power given up by the older digimon, Imperialdramon Dragon Mode triumphs against SkullSatamon by mode changing into his Fighter Mode!",
    44: "Yukio Oikawa and his cronies kidnap Ken, and use his Dark Spore to create new ones to implant in gathered children. Meanwhile, Daemon's servants engage the DigiDestined, and, in order to win, the DigiDestined must kill both of them.",
    45: 'Oikawa, having no more use for Ken, attempts to hand him off to Daemon, however, Davis intervenes. The other DigiDestined arrive, and with their help, Ken is able to open a gate to the Dark Ocean and send Daemon through it.',
    46: 'BlackWarGreymon confronts Oikawa, who tells him the truth about his creation. The digimon tries to destroy Oikawa, but is stopped by both WarGreymon (which was the result of another power boost Agumon received from Azulongmon) and Imperialdramon Fighter Mode. After a fierce battle, they plead with BlackWarGreymon to befriend them.',
    47: "One of the children's Dark Spores grows into a Dark Flower, which is harvested by Oikawa despite the DigiDestined's best efforts to stop him. Cody's grandfather tries to convince Oikawa to give up villainy, but fails. Before Oikawa can kill him, however, BlackWarGreymon takes the fatal blast. The dying mega uses the last remnants of power to seal the digital gate at Highton View Terrace.",
    48: "Oikawa and the children infected with the Dark Spores try to go to the Digital World, but, due to BlackWarGreymon's sealing of the gate, travel to a different world, where MaloMyotismon, who had hidden within Oikawa ever since his defeat, makes his appearance.",
    49: 'MaloMyotismon tempts the DigiDestined with illusions of their dreams coming true, but Davis, whose dream was that ExVeemon could grow more powerful to defeat the villain, guides them out. The others follow his example, causing the Digimon to evolve into all their forms at once.',
    50: "The six DigiDestined, assisted by DigiDestined all over the world and Oikawa's gathered children, destroy MaloMyotismon. Oikawa is left dying in the dream dimension and uses the power of the dimension to help restore the Digital World to its original state. Twenty-five years later, when everyone in the Real World has a Digimon partner, both groups of DigiDestined are grown and their children now hold the responsibility of protecting the worlds.",
}

# Single Eel episodes whose lookups come back empty: (title, season, episode) -> (name, synopsis)
EPISODE_PINS = {
    ("Digimon Adventure 02", 1, 2): ("The Digiteam Complete", AD02_SYNOPSES[2]),   # TMDB name, IMDb synopsis
    ("Digimon Adventure 02", 1, 3): ("A New Digitude", AD02_SYNOPSES[3]),          # TMDB came back empty
    ("Sealab 2021", 1, 12): ("Stimutacs",                                           # Wikipedia; lookups empty
        'Sparks starts pushing a new, "mostly kelp" energy pill that proves to be highly addictive.'),
}

# Eel shows that keep S/E and a description but never show an episode name (sub-title)
# SEGMENT STANDARD for sketch shows: segments joined with " / "; a sentence keeps its period,
# a bare name doesn't; one period closes the list.
#   "Intro.Sketches include:   A   Cops In Egypt"  ->  "Intro: A / Cops in Egypt."
#   "Sketches: — A: x — B: y."                      ->  "A: x. / B: y."
# In Living Color has its own form (_ilc_split): "Sketches include: A / B / Close featuring X."
# The feed separates segments with "•", line breaks / runs of spaces, or a spaced dash.
SKETCH_SPLIT = {"The Kids in the Hall", "The Ben Stiller Show", "The Whitest Kids U'Know"}
STUNT_LIST = {"Jackass"}         # "1. A - 2. B - 3. C"  ->  "Stunts: A / B / C."

def _stunt_split(desc):
    parts = [p.strip(" -–—") for p in re.split(r"(?:^|\s+[-–—]?\s*)\d{1,2}\.\s+", desc.strip()) if p.strip(" -–—")]
    if len(parts) < 2:
        return desc
    d = " / ".join(parts)
    return "Stunts: " + (d if re.search(r"[.!?]$", d) else d + ".")

KITH_SKETCHES = {   # Wikipedia episode lists (seasons 1-5 + 2022 season 6); pilot = S01 E00
    (1, 0): ["You Millionaires!", "Guys On A Break", "Crush Your Head Part 1", "Brian's Bombshell", "Cabbage Head", "Crying Guy", "Crush Your Head Part 2", "Rusty", "David Foley's Power/Mark McKinney's Confession", "Crush Your Head Part 3", "But Do You Love Me?", "Buddy Cole", "Naked For Jesus", "Reg", "Crush Your Head Part 4"],
    (1, 1): ["Call Girls", "The Eradicator", "Ballet", "Crushing Your Head Part 2", "Cause of Cancer", "Pear", "Kathie and the Blues Guy", "Crushing Your Head Part 3"],
    (1, 2): ["Thirty Helens 1", "Sketch Comedy", "Thirty Helens 2", "Cabbage Head: Restaurant", "Tractor", "Sarcastic Guy", "Buddy's Better", "Thirty Helens 3", "Womyn"],
    (1, 3): ["Gunslinger II", "Gorilla", "Hey Man", "Citizen Kane", "Contact Lenses", "Hey Man 2", "Salty Ham", "Hey Man 3"],
    (1, 4): ["Déjà Vu", "Asshole", "The Daves I Know", "Menstruation", "House Rules", "The Dinner", "Sick of the Swiss", "Country Doctor"],
    (1, 5): ["Indian Drum", "Geralds", "Crushing Disco 1", "Good Grampa", "Explore Scott", "Are Extraterrestrials Dull?", "Elvis", "Crushing Disco 2"],
    (1, 6): ["Thirty Helens 1", "Bored Robbers", "Running Faggot", "Thirty Helens 2", "Flogging", "The Trucker", "Can I Keep Him?"],
    (1, 7): ["Hotel La Rut", "Plummet", "Hotel La Rut 2", "First Poem", "Fletcher Christian", "Hotel La Rut 3", "Joymakers"],
    (1, 8): ["Ping Pong", "The Vacation", "Ping Pong 2", "Chain Gang", "Banker Doesn't Like Us", "Dinosaurs", "Ping Pong 3", "Tony Comes to Dinner", "Banker Doesn't Like Us 2"],
    (1, 9): ["A Place to Die", "Secretaries", "A Place to Die 2", "Preacher", "Weston", "A Place to Die 3", "Teddy Bears' Picnic"],
    (1, 10): ["Hoopla", "McGuillicutty and Green", "Wake Up!", "MacIntyre Name", "One Step at a Time", "Nobody Likes Us", "McGuillicuty and Kurosawa", "Three for the Moon"],
    (1, 11): ["Night of the Living Dead", "Can Never Go Home", "Thirty Helens Coleslaw", "Under Control", "Gunslinger I", "Star-Crossed Lovers", "Thirty Helens Hawaii", "Barbershop"],
    (1, 12): ["Turning Over", "Mood Swing", "Billy Dreamer 1", "Folk Music", "Who's Gay in Hollywood?", "Billy Dreamer 2", "Skoora!"],
    (1, 13): ["Signs of Loneliness", "Networking", "Lopez 1", "Fat Hitch-Hiker", "Lopez 2", "No Regrets", "The Lamp", "Lopez 3", "Indian Woman", "Lopez 4"],
    (1, 14): ["Editors Intro", "Editors (Film)", "Break Up", "I Lied", "Dull Death", "I'm A Cat", "My Routine", "Schoolroom", "Editors Finale"],
    (1, 15): ["Death Row", "White Guy", "Crazy Love", "Buddy's Island", "Captain Alan", "Mechanic", "Baby"],
    (1, 16): ["The Floater", "Is He?", "Thirty Helens: Pens", "Manny Coon", "Thirty Helens: Minds", "Bass Player", "Compensation", "Thirty Helens: Disagree", "Power of My Cock"],
    (1, 17): ["Boo!", "Dracula", "The Middle", "Crushing Girlfriend", "Mass Murderer", "B & K", "Beautiful Women"],
    (1, 18): ["Love Me", "Stinky Pink", "Premise Beach", "Crouton", "Olympics", "Premise Beach 2", "Shitty Soup", "She's Gone"],
    (1, 19): ["Hey Baby", "Island Boys", "Can't Kill Rock", "Tarantula", "Cat's Away", "Mutilated", "Car Ride", "Owww"],
    (1, 20): ["Fat Man", "How We Met", "Thirty Helens: Photos", "Bank People", "Double Date", "Buddy is Canadian", "Buddy Holly", "Thirty Helens: Helens", "Dr. Seuss Bible"],
    (2, 1): ["Spring", "Comfortable", "Trucker #2", "Hard Day", "Off Swingin'", "The Doctor", "Bobby and the Devil"],
    (2, 2): ["Cops: O Canada", "Trapper", "Cabbage Head: Old Friends", "Not Working Out 1", "The Loner", "Not Working Out 2", "Simon and Hecubus", "Not Working Out 3", "Girls of Summer"],
    (2, 3): ["Mark's Newscast: Paper Airplanes", "Sizzler & Sizzler", "Pageant", "Tony and Nick", "Mark's Newscast: Meech Lake", "A Little Something", "Phone", "Touch Paul Bellini Contest"],
    (2, 4): ["Nutty Bunnies", "Queer Nation", "Cops: Uniform", "Excellent Dinner", "Cops: Stanze", "The Parrot", "Cops: Running Naked", "Customer", "On the Run"],
    (2, 5): ["The Jury", "Cops: Shootout", "Prisoner", "Sizzler and the Bank", "Cops 17: 211 In Progress", "Chicken Lady", "Drugs Are Bad", "Cops: Prisoner", "Clean Sheets", "Justice"],
    (2, 6): ["Second Novel", "Baboon", "Hair Loss", "Conversation", "Buddy: Wood Nymph", "Anecdote", "Groovy Teacher"],
    (2, 7): ["Lady is a Tramp", "Meet the Geralds", "I'm English", "Lady is a Tramp Part II", "Painting A Chair", "The Lack O Trust Blues", "Lady is A Tramp Part III"],
    (2, 8): ["I Can't Play the Piano", "Democracy", "Tampa Bay", "Cops: Goose", "Freak", "Cops: Tony Baldwin", "Seminar", "Celebrity", "Liposuction"],
    (2, 9): ["Cops: Dream", "Crushing Hospital", "Cops: Dad", "Daddy Drank", "The Leash", "Cops: Shelley Long", "Knocked Out", "The Leash: Shelley Long", "The Last Straw", "Parenting", "Dead Dad"],
    (2, 10): ["Guess Your Weight", "Go For Guilt", "Hustlers: Math Teachers", "Fag Basher", "Friendly Rivals", "Show Within A Show", "Mr. Hugula", "Housework Hustlers", "Chocolate", "Kevin Eats While Showering."],
    (2, 11): ["Fact #2", "That's America", "Prisoner's Jam", "Fact #3", "Cuttin' It Close 1", "Secret of Broadway", "Cuttin' It Close 2", "Hustlers: Richard Nixon", "Mispronouncer", "Fact #3A", "Dead Fish", "A Walk with the Queen"],
    (2, 12): ["Cops: Bubble Bath", "How I Sleep", "Old Friends", "Standing", "Vegas", "Carpenter", "Cops: Daughter", "Encounter"],
    (2, 13): ["Cops: Good Cop Bad Cop", "Brad & The Phone", "Fact: Uncle Tony", "Book Bottle Blonde", "Cops: Money", "Shoes", "Evil T", "Fact: Bigfoot", "Heckler", "Fact: 45 Years of Love", "The Long Note"],
    (2, 14): ["Report", "Gandar 1", "M. Piedlourde Court un Marathon", "Jazz Music", "Gandar 2", "Touch Bellini #1", "The Affair", "M. Piedlourde Essait L'Auto", "Queen to Queen"],
    (2, 15): ["M. Piedlourde Donne Un Coup De Pied Au Ballon", "Scott's Not Gay", "First Time", "Bad News", "Poo Guy", "M. Piedlourde A Une Rendez-Vous", "Victim", "Night of the Cow", "M. Piedlourde Sur La Lune"],
    (2, 16): ["One of These Five Men", "Cincinnati Kid", "Career Ending 2", "30 Second Stories: Joe", "No Words", "30 Second Stories: Dump", "Career Ending 1", "The Trip", "Wild Weekend"],
    (2, 17): ["Thousand Dollars", "Cops: Towing", "Decorator 1", "Headcrusher: Rival", "Shortest", "Bellini Finale", "Cops: Graveyard", "Governor", "Ham of Truth", "Decorator 2"],
    (2, 18): ["Clandestine Meeting 1", "The Letter", "Plungers", "Clandestine Meeting 2", "Fact: Aliens Are Super Intelligent", "Mr. Pin", "Liza's Party", "Clandestine Meeting 3"],
    (2, 19): ["The Cure", "Secretaries: Logey", "30 Second Stories: Tess", "Directions", "Excellent Guy: Big Brother", "30 Second Stories: Office Party", "Taxpayer", "30 Second Stories: Fries", "Into The Doors"],
    (2, 20): ["Lively Party", "Butcher Shop", "Cops: Sexism", "Who's To Blame", "Cops: Clouds", "Having Tea", "Faux Pas", "Cops: Partners", "Messages", "Tube Top Justice", "Hazy Movie"],
    (3, 1): ["Plane", "Body Conscious", "Cabbie: Bigot", "Chicken Lady Show", "Cabbies: Pris", "Cops: Abuse", "Small C", "The Pen", "Cops: Movie", "Touch Me There"],
    (3, 2): ["Clothes Make the Man", "Can't Sleep", "Tiggy", "I Can Live With That", "Excellent TV", "Can't Sleep 2", "Girl Drink Drunk"],
    (3, 3): ["Asleep on the Job", "Measure", "Nervous Break(fast) Down", "Raise 1", "Gimmel 100", "Raise 2", "Tammy"],
    (3, 4): ["Golf", "Earring", "Flying Pig 1", "Queen's Address", "Flying Pig 2", "Academy Awards", "Cops: Flying Pig", "Chop Chop", "Flying Pig 3"],
    (3, 5): ["Presentation", "Tanya's Goodbye", "Open Letter 1", "Tucker", "Open Letter 2", "Until Proven Guilty", "Underage"],
    (3, 6): ["Cops: Night 1", "Accents", "Original Bat", "Bingo", "Drag Revolution", "Cops: Night 2", "Teamwork", "Cops: Night 3"],
    (3, 7): ["Mom or Dad", "Evol", "Same As Bruce", "Mocking", "Sacking All Admirals", "Waiting Room", "Kidnapped"],
    (3, 8): ["Genius", "Gut", "Wedding Virgin", "Terrier", "Wedding Toast", "Freedom of Speech", "Wedding Objection", "Excellent Patio"],
    (3, 9): ["Cops: Old Lady", "The Gift", "Babysitter", "M. Piedlourde Met ses Pantalons", "Paris", "Street Singers", "M. Piedlourde: Deteste Le Film", "Macaroni"],
    (3, 10): ["Fact: Stone", "After the Film", "Replaced 1", "Grandpa Geralds", "Wages", "Replaced 2", "Haggle", "Fact: Uncle", "Captain Calm", "Fact: Strike", "Replaced 3"],
    (3, 11): ["Girls", "Mr. Right", "He's Hip 1", "Extreme", "He's Hip 2", "Harassment", "He's Hip 3", "Stay Down"],
    (3, 12): ["Cops: Opera", "Back on the Horse", "Ed", "Cops: Shift", "Buddy's Date", "Tea Factory", "Cops: Asleep", "Pickle"],
    (3, 13): ["Boxing", "Pizzeria", "On the Subject of Me: Cow", "Bartending School", "On the Subject of Me: Caricature", "The Sudelmans", "On the Subject of Me: Moustache", "My Horrible Secret"],
    (3, 14): ["Poem: 99 Bottles", "Funeral Home", "Poem: The Fall", "The King", "Advice", "Scar", "Poem: The Empress", "Emergency Troupe Meeting"],
    (3, 15): ["Cops: Potato", "Serial", "Gross 1", "Cops: Thinking", "Home Alone", "Opened Up", "Gross 2", "Shirlers"],
    (3, 16): ["Resemble", "Treatment", "Fact: Ears", "Night Train", "Garbage Man", "Fact: Vanilla Ice", "Bauer"],
    (3, 17): ["Father Figure 1", "God", "Darcy & Francesca", "Father Figure 2", "Letters from a Sick Bed", "Joint", "Father Figure 3", "Joint Tag"],
    (3, 18): ["Old Yeller 1", "Skeletons", "Ugly Situation", "Vicky", "Old Yeller 2", "Armada", "Horsey"],
    (3, 19): ["What", "Cattle Call", "Clock Radio", "Excellent Mom Frame", "Cattle Call 2", "Long Story", "Celebration"],
    (3, 20): ["On the Subject of Me: Spleen", "Chicken Wedding", "Whatever", "Regrets", "Check-Up", "On the Subject of Me: Caesarian", "Spy Models"],
    (4, 1): ["Cameraman Memorial", "Connecting With My Dog", "Taxi Birth", "Hookers: Undercover", "Repair", "Hair Styles", "Rude Awakening", "Hookers: Tourist", "Would You Do An Alien?", "Work Pig"],
    (4, 2): ["Showdown: Phone Call (Parents)", "Age", "Showdown: Good Looking", "Darill Dream", "Showdown: Creature", "Virtual Sex", "Deer By The Water", "The Escape Artist"],
    (4, 3): ["Fiore!", "Hookers: Holdin' Out", "Fantasy", "Plastic Surgeon", "Hookers: Ventolin", "Can You Dig It?", "The Big House", "The Pains", "Hookers: John Wayne"],
    (4, 4): ["The Pardoning", "No Contest", "Showdown: Fish", "Hookers: Phone Sex", "Evil Patients", "Showdown: Bruce and Dave", "Cheating", "The Sandwich People", "Mr. Wrong", "Mrs. Ondaatje"],
    (4, 5): ["Newscasters", "The Fun Never Stops", "Perks", "Neckbone", "So Says You", "Sex Girl Patrol"],
    (4, 6): ["Deer By the Water: Radio", "Cathy", "Apartment Games 1", "Knife Sharpener", "Food", "Apartment Games 2", "Forceful Friends", "Maria", "Apartment Games 3"],
    (4, 7): ["The Beatles", "Chicken Lady Homecoming", "He's Hip: Hiring 1", "Patient/Doctor", "Things to Do", "He's Hip: Hiring 2", "He's Hip: Hiring 3", "Judy Fran & Gaugin"],
    (4, 8): ["Hookers: Rich Guy", "Gavin: Religion", "Try It Now!", "Just Terrific", "Hookers: Puppet", "Coincidence", "Listening In", "Hookers: New Coke", "Thanksgiving"],
    (4, 9): ["Chalet 2000: A Hilarious Episode-Long Sketch Starring Buddy and the Queen of the United Kingdom"],
    (4, 10): ["Receptionist", "Walk a Mile In My Shoes", "Cops: Rookie Trick Question", "A Soulfulness They Never Had", "Cops: Rookie Coffee", "Answering Machine", "Celebrity", "Cops: Rookie Puke", "Divorce Court"],
    (4, 11): ["Alan Bouvier", "Career Crisis", "Nice Day For Work", "Hookers: Plastic Surgery", "Armada: Understudy", "Hookers: Commitment", "Lost and Found", "Clothesline", "Hookers: Too Easy", "Comfortable High"],
    (4, 12): ["Luck", "Fine Line", "Tuck It In", "Losing My Religion", "Serpico", "The Hangover", "Wild Man"],
    (4, 13): ["Cops: Fridge", "Third Time Lucky", "Cops: Spring", "Exposed", "Hookers: Documentaries", "Nudity", "Cops: Europe", "Business World", "Katnapped"],
    (4, 14): ["Cannibal", "Children", "Bellini Contest", "Wrong Number", "Tammy: Roses", "Borrowed Art"],
    (4, 15): ["New Guy", "Dad and Son Phone Call", "Cops: Puck", "Clear the Air", "Seat 12B", "Cops: Hair", "Roller Bladers", "Love and Sausages"],
    (4, 16): ["Guilt", "The Kathi's: Monday Meeting", "The Voices", "Steps: Hot", "Becoming A Man", "Steps: Drag", "The Collector", "Steps: Issues"],
    (4, 17): ["Pops", "Poker Face", "Cheers", "Cops: Worms", "The Nap", "Cops: Hungover", "Contest", "Just One Bite"],
    (4, 18): ["Hookers: Transvestite", "Excellent Composer", "Hookers: Movie Star", "Quarter Life Crisis", "Cemetery", "Drunk As a Crow", "Advantage"],
    (4, 19): ["People: Bike Courier", "Ricardo", "Chargin' Ya", "Atrium", "People: Winnipeg Chick", "Art Studio", "People: Hopeless Romantic", "Surrogate"],
    (4, 20): ["Cabbie", "Seminar: \"Gezbo\"", "Diploma", "Cabbie Two", "On Board", "Scary Sandwich", "Extreme Argument"],
    (5, 1): ["Idiot Boy: Assistant", "Cops: Interrogation 1", "Feelyat", "Cops: Interrogation 2", "Catching Up", "Martyr", "Cops: Interrogation 4", "The Beard"],
    (5, 2): ["Cops: Interrogation 5", "Please Please Please", "Special Sauce", "Chance Meeting", "Cops: Interrogation 7", "Document", "Grizzly", "Cops: Interrogation Finale"],
    (5, 3): ["Hookers: Drum Up Business", "How To", "Just One Guy", "Hookers: Rap Music", "Por-eef", "Jug Head", "The Hit"],
    (5, 4): ["God is Dead", "New Boots", "Hookers: Porno", "Rockey", "Hookers: Price List", "Montreal 2", "Hookers: Clock", "Dessert"],
    (5, 5): ["Steps: Lesbian & Gay Pride", "Waiter With Stumps For Hands", "Squealin'", "Gavin: Leaking", "Steps: Protest", "Good to Cry 2", "Steps: Drag Queens & Leather People", "Sounds"],
    (5, 6): ["Cruisin' For a Bruisin' 1", "Teen Reporters", "Mad With Power", "Sick About Crime", "Business Opportunity", "Cruisin' For a Bruisin' 2", "New Poets New Philosophers", "Cruisin' For a Bruisin' 3", "Each Day We Work"],
    (5, 7): ["Slo-Mo", "Relocation", "Hookers: Heart", "Lookin' For Love", "Take A Letter", "Hookers: Date", "Duck Blind", "Hookers: Skanky", "Big In France"],
    (5, 8): ["Call Me 1", "Hobby Horse", "Old People", "Got Ya", "Call Me 2", "Step Class", "Call Me 3", "Needed Elsewhere"],
    (5, 9): ["Steps: Parents", "Loud American Shopping", "Loves Ya", "The DT's", "Great Ideas", "At the Movies"],
    (5, 10): ["Small Town Pride", "Last Call", "Lovers 3", "The Bank", "Elk", "The Trick", "Lovers 4", "My Training"],
    (5, 11): ["Test Tube Baby", "Dry Cleaners", "Hookers: Kid", "Dignity", "Let Sleeping Dogs Lie", "Hookers: Mom", "Problem With Relationships"],
    (5, 12): ["Good Connection", "Extreme Roommates", "Armada: Check 1", "Shoe Shine", "The Monkeys", "Under Dog", "Armada: Camera Man", "Danny Husk: Husk Musk"],
    (5, 13): ["Poor Richard", "Bartending Wedding", "Hookers: Hopeful", "Darn Near Puked", "Hookers: Boyfriend", "Activist: Die", "Armada: Mute", "Dance"],
    (5, 14): ["Cops: Looting", "It's Nothing", "The Bikini Inspector", "Cops: Guns Fired", "Yes Minister", "Written in Haste", "High-Tech Car Alarm"],
    (5, 15): ["Uncouth", "Play Back", "Penny", "Brucio", "All's Fair in Love", "Fran: Identity"],
    (5, 16): ["Secret Pleasure", "Errands", "Gazebo", "What If?", "Experiment"],
    (5, 17): ["Creative Possibilities", "Butch's Phone Sex Party", "Weekend With Daddy", "Living Proof", "Big Bucks"],
    (5, 18): ["Cops: Why", "Personal", "Exercise", "Steps: Cause of AIDs", "Bye Stan", "Bellini Day"],
    (5, 19): ["Francesca Syntax", "Sperm Bank 1", "Unannounced", "Sperm Bank 2", "Impulsive", "Sperm Bank 3", "Operation", "Sperm Bank 4"],
    (5, 20): ["Armada: Check 2", "Crowd Control", "Encyclopedia", "Junk Mail", "Armada: Nice Face", "Liquidation", "Sam and Janet", "Stair Climber"],
    (5, 21): ["Bellini Opening", "Armada: But Does Armada Make It?", "Tribute to Berman", "Empty Bar", "Things We Couldn't Show", "AT and Death", "Bellini Speaks"],
    (6, 1): ["The Curse", "Money Mart", "The Last Fax", "Friends of Kids in the Hall: Donovan", "Foodie's Tarte", "60 on the Pole", "Don and Marv Discuss KITH"],
    (6, 2): ["Speed Racer", "Drop Average Pt. 1", "The Last Gloryhole", "Drop Average Pt. 2", "Imaginary Girlfriend", "Friends of Kids in the Hall - Charlene", "Masturbation Policy"],
    (6, 3): ["Doomsday DJ PT 1", "Ambumblance", "Doomsday DJ PT 2", "Shakespeare's Bust", "Friends of Kids in the Hall: Ron", "Gut Spigot", "Danny's New Shoes", "Doomsday DJ PT 3"],
    (6, 4): ["Super Drunk PT 1", "Hotel la Rut", "Super Drunk PT 2", "Friends of Kids in the Hall: Aaron", "Antique", "Super Drunk PT 3", "The Patrol"],
    (6, 5): ["We're Having a Baby", "Couple's Counseling PT 1", "Cats", "Couples Counseling PT 2", "Surprise", "Couples Counseling PT 3", "Friends of Kids in the Hall: Jill", "Assassin"],
    (6, 6): ["Don and Marv: Amazon", "The Baby", "Fran and Gordon PT 1", "Friends of Kids in the Hall: Michael", "Flags of Mark", "Fran and Gordon PT 2", "Cops - Parade", "Bananas", "Don and Marv Reach the End of the Hall", "Fran and Gordon PT 3"],
    (6, 7): ["Taddli Guy - No Smoking", "Lukewarm", "Taddli Guy - Recycle Right", "The Eradicator", "Taddli Guy - No Dancing", "Friends of Kids in the Hall: Lainie; The Professor"],
    (6, 8): ["I'm Not Crazy", "I Just Lost My Glasses", "Must Wash Hair", "Friends of Kids in the Hall: Sasha", "Much too Much", "My Card", "Cliffhanger", "Don and Marv - Reburial"],
}

def _kith_desc(season, ep):
    """Kids in the Hall: Wikipedia sketch list in the segment standard -> "Sketches: A / B / C." """
    items = KITH_SKETCHES.get((season, ep))
    if not items:
        return None
    d = " / ".join(re.sub(r"(?<=\w )A(?= \w)", "a", _segment_case(x)) for x in items)   # "Guys on a Break"
    return "Sketches: " + (d if re.search(r"[.!?]$", d) else d + ".")


def _segment_case(item):
    """Bare sketch names get title-case small words ('Cops In Ancient Egypt' -> 'Cops in Ancient Egypt')."""
    if re.search(r"[.!?:;]", item[:-1]):
        return item                                    # a sentence, not a name: leave it alone
    w = item.split(" ")
    return " ".join(x.lower() if 0 < i < len(w) - 1 and x.lower() in _SMALL and x[:1].isupper()
                    and x[1:].islower() else x for i, x in enumerate(w))

def _sketch_split(desc):
    """Apply the segment standard (above). Runs before the em-dash pass, so separators are still " - "."""
    d = re.sub(r"^.*?\n\s*\n(?=(?:Sketches|Skits):)", "", desc, flags=re.S)   # drop a bare name list first
    m = re.search(r"(?i)\b(?:sketches|segments|skits)(?:\s+include)?\s*:", d)
    intro, body = (d[:m.start()].strip(), d[m.end():]) if m else ("", d)
    body = re.sub(r"^\s*[—–-]\s+", "", body.strip())
    if "•" in body:
        parts = re.split(r"\s*•\s*", body)
    elif re.search(r"\n|\s{3,}", body):
        parts = re.split(r"\s*\n\s*|\s{3,}", body)
    else:
        parts = re.split(r"\s+[—–-]\s+", body)
    parts = [_segment_case(p.strip()) for p in parts if p.strip()]
    # sentences keep a period; bare names don't; one period closes the whole list
    _end = r"[.!?…]['\"”’)]*$"
    parts = [p if re.search(_end, p) or not re.search(r"[:;]|(?<!\bMr)(?<!\bMrs)(?<!\bMs)(?<!\bDr)(?<!\bSt)\.\s", p) else p + "." for p in parts]
    parts = [p.rstrip(".") if i < len(parts) - 1 and not re.search(r"[:;]|(?<!\bMr)(?<!\bMrs)(?<!\bMs)(?<!\bDr)(?<!\bSt)\.\s", p) and not p.endswith("..")
             and not re.search(r"\b[A-Z][a-z]?\.$", p) else p for i, p in enumerate(parts)]
    if parts and not re.search(_end, parts[-1]):
        parts[-1] += "."
    if intro and parts:                                # "Intro: First. / Second."
        return re.sub(r"[.:;,\s]+$", "", intro) + ": " + " / ".join(parts)
    return " / ".join(([intro] if intro else []) + parts)

FINAL_TITLES = {   # Eel channels: show-name fixes applied on the way out (lookups keep the feed name)
    "Pee-Wee's Playhouse": "Pee-wee's Playhouse",
}
SUB_FIXES = {      # Eel channels: episode-name fixes, (show, old) -> new; show "*" = any
    ("Fish Hooks", "Adventues in Fish-Sitting"): "Adventures in Fish-Sitting",
    ("In Living Color", "Hour of Power: Tag Team Evangalists"): "Hour of Power: Tag Team Evangelists",
    ("In Living Color", "Best-of episode - Valentine's Show"): "Valentine's Show",
    ("Pepper Ann", "Presenting Stewart Walldinger"): "Presenting Stewart Waldinger",
    ("Pee-wee's Playhouse", "Playhouse In Outer Space"): "Playhouse in Outer Space",
    ("Shaun the Sheep", "Hard To Swallow"): "Hard to Swallow",
    ("Shaun the Sheep", "Bull Vs Wool"): "Bull vs Wool",               # British show: no full stop after "vs"
    ("Shaun the Sheep", "Bitzer Puts His Foot In It"): "Bitzer Puts His Foot in It",
    ("The Secret World of Alex Mack", "The Secret World Of Ray Alvarado"): "The Secret World of Ray Alvarado",
    ("KaBlam!", "Won't Stick To Most Dental Work"): "Won't Stick to Most Dental Work",
    ("Darkwing Duck", "Cleanliness is Next to Badliness"): "Cleanliness Is Next to Badliness",
    ("Goosebumps", "My Best Friend is Invisible"): "My Best Friend Is Invisible",
    ("*", "The Trap is Sprung"): "The Trap Is Sprung",          # Dragon Ball (1986), saga in the title varies
}

def _eel_names(title, sub):
    """Eel channels, final names: show-name fixes, episode-name fixes, and a story name that
    repeats in the episode name ("The Dark Phoenix: The Dark Phoenix: Part 3" -> "The Dark Phoenix: Part 3")."""
    title = FINAL_TITLES.get(title, title)
    if sub:
        sub = SUB_FIXES.get((title, sub)) or SUB_FIXES.get(("*", sub)) or sub
        m = re.match(r"^(.+?): \1(?=:|$)", sub)
        if m:
            sub = m.group(1) + sub[m.end():]
    return title, sub

def _eel_tidy(s, desc=False):
    """Eel channels only: source-text glitches fixed on the way out.
    Backtick and curly quotes -> straight ' and " (all fields). Descriptions also: trailing "Source: X" credit dropped,
    space after a semicolon ("plugged;OCD" -> "plugged; OCD"), no space before a comma or full stop
    ("bush , but" -> "bush, but"; not ! ? : -- ZEN!TH's French spacing lives outside build_eel anyway)."""
    if not s:
        return s
    s = s.replace("`", "'").replace("\u2019", "'").replace("\u2018", "'").replace("\u201c", '"').replace("\u201d", '"')
    if desc:
        s = re.sub(r"\s*\bSource:\s*[^\n]*$", "", s).rstrip()
        s = re.sub(r";(?=[A-Za-z])", "; ", s)
        s = re.sub(r"(?<=\w) +([,.])(?=\s|$)", r"\1", s)
    return s

def _ilc_split(desc):
    """In Living Color: 'Sketches include: "A" (cut from DVD) "B" "C" in "D" Close featuring X performing "S"'
    -> 'Sketches include: A / B / "C" in "D" / Close featuring X performing "S."'
    Drops (repeat from ...) / (cut from DVD) notes; keeps other notes such as guest stars."""
    m = re.match(r"(?is)\s*sketches\s+include\s*:?\s*(.*)$", desc)
    if not m:
        return desc
    body = re.sub(r"\s*\((?:[^()]*?(?:repeat|cut from|dvd)[^()]*)\)", "", m.group(1), flags=re.I).strip()
    if " / " in body:
        # source lists can carry empty slots ("/ Velma II / / / Cephus ...") -> drop lone slashes
        items = [x.strip().strip("/").strip() for x in body.split(" / ")]
        items = [x for x in items if x]
    elif '"' in body:
        items, cur = [], ""
        for tok in re.split(r'("[^"]*")', body):
            if not tok.strip():
                continue
            if tok.startswith('"'):
                if cur and re.search(r"\b[a-z]+$", cur):       # ... in "X" / performing "Song"
                    cur += " " + tok
                else:
                    if cur: items.append(cur)
                    cur = tok
            else:
                g = tok.strip()
                pm = re.match(r"(\([^()]*\))\s*(.*)$", g)     # a note "(with guest star ...)" stays with its sketch
                if pm and cur:
                    cur += " " + pm.group(1); g = pm.group(2).strip()
                    if not g:
                        continue
                if g[:1].islower() or g[:1] in "(,;:":          # continues the current sketch
                    cur = (cur + " " + g).replace(" ,", ",") if cur else g
                else:                                         # "Close featuring ..." starts a new one
                    if cur: items.append(cur)
                    cur = g
        if cur: items.append(cur)
    else:
        return desc
    items = [re.sub(r'^"([^"]*)"(\s*\([^()]*\))?$', r"\1\2", x.strip()).rstrip(".") for x in items if x.strip()]
    out = "Sketches include: " + " / ".join(items)
    if re.search(r'"$', out) and not re.search(r'[.!?…]"$', out):
        out = out[:-1] + '."'                                # American style: period inside the quote
    elif not re.search(r'[.!?…]["”’)]*$', out):
        out += "."
    return out

NO_SUBTITLE = {"The State (1994)", "The Adam and Joe Show", "The Kids in the Hall"}

# Eel-only blurbs (Eel's renamed blocks; Fizz's "Looney Tunes" keeps FIXED_DESC's)
EEL_FIXED_DESC = {
    "Acme After Hours": ("Warner Bros. mayhem, airing in Eel prime time.\n\n"
                     "Bugs Bunny, Daffy Duck, Porky Pig, Elmer Fudd, Yosemite Sam, Sylvester and Tweety, the "
                     "Tasmanian Devil, Foghorn Leghorn, Pepé Le Pew, Marvin the Martian, and Wile E. Coyote, one "
                     "Acme delivery away from catching the Road Runner.\n\n"
                     "That's not all, folks."),
}

# Display titles, applied after every lookup (so TMDB/IMDb still search under the feed's name)
DISPLAY_TITLES = {
    "Shaun The Sheep": "Shaun the Sheep",
    "American Dragon Jake Long": "American Dragon: Jake Long",
    "Kick Buttowski Suburban Daredevil": "Kick Buttowski: Suburban Daredevil",
    "Clerks": "Clerks: The Animated Series",            # the 2000 cartoon, not the 1994 film
    "RENO 911! Miami (2007)": "Reno 911!: Miami (2007)",
    "Reno 911! Miami (2007)": "Reno 911!: Miami (2007)",
}
BEYBLADE_SEASONS = {2: "Beyblade - V-Force", 3: "Beyblade - G-Revolution"}   # season 1 stays "Beyblade"

# Samurai Jack: every episode is numbered I-LII (seasons 1-4, 13 each) + XCII-CI (season 5, numeral
# only). Sub-title = "XXI: Jack and the Dragon"; stories split over episodes get ": Part N".
SAMURAI_JACK = [
    "The Premiere Movie: Part 1", "The Premiere Movie: Part 2", "The Premiere Movie: Part 3",
    "Jack, the Woolies and the Chritchellites", "Jack in Space", "Jack and the Warrior Woman",
    "Jack and the Three Blind Archers", "Jack vs. Mad Jack", "Jack Under the Sea", "Jack and the Lava Monster",
    "Jack and the Scotsman", "Jack and the Gangsters", "Aku's Fairy Tales",
    "Jack Learns to Jump Good", "Jack Tales", "Jack and the Smackback", "Jack and the Scotsman II",
    "Jack and the Ultra-Robots", "Jack Remembers the Past", "Jack and the Monks", "Jack and the Dragon",
    "Jack vs. the Five Hunters", "Jack vs. Demongo, the Soul Collector", "Jack Is Naked",
    "Jack and the Spartans", "Jack's Shoes",
    "Chicken Jack", "Jack and the Rave", "Couple on a Train", "Jack and the Zombies", "Jack and the Scarab",
    "Jack and the Traveling Creatures", "Jack and the Annoying Creature", "Jack and the Swamp Wizard",
    "Jack and the Haunted House", "Jack, the Monks, and the Ancient Master's Son",
    "The Birth of Evil: Part 1", "The Birth of Evil: Part 2", "Jack and the Labyrinth",
    "Jack vs. the Ninja", "Robo-Samurai vs. Mondo-bot", "Samurai vs. Samurai", "The Aku Infection",
    "The Princess and the Bounty Hunters", "The Scotsman Saves Jack: Part 1", "The Scotsman Saves Jack: Part 2",
    "Jack and the Flying Prince and Princess", "Jack vs. Aku", "The Four Seasons of Death", "Tale of X-49",
    "Young Jack in Africa", "Jack and the Baby",
]

def _roman(n):
    out = ""
    for v, r in ((100, "C"), (90, "XC"), (50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")):
        while n >= v:
            out += r; n -= v
    return out

_ROMAN_VALUE = {_roman(i): i for i in range(1, 102)}

def _display(title, sub, season, ep):
    """Final title / sub-title as shown in the guide."""
    if title == "Trailer Park Boys" and sub and re.fullmatch(r"The Movie \(2006\)", sub):
        return "Trailer Park Boys: The Movie (2006)", None
    if title == "Beyblade" and season in BEYBLADE_SEASONS:
        title = BEYBLADE_SEASONS[season]
    if title == "Samurai Jack" and season and ep:
        num = (sub or "").strip()
        n = _ROMAN_VALUE.get(num) if num else None        # the numeral the source gave wins
        if n is None and 1 <= season <= 4 and 1 <= ep <= 13:
            n = (season - 1) * 13 + ep
        if n and n <= len(SAMURAI_JACK) and (not num or num in _ROMAN_VALUE or num == SAMURAI_JACK[n - 1]):
            sub = f"{_roman(n)}: {SAMURAI_JACK[n - 1]}"
        elif season == 5 and 1 <= ep <= 10 and not sub:
            sub = _roman(91 + ep)                          # XCII-CI: the show gives no names
    return DISPLAY_TITLES.get(title, title), sub

# Eel Channel segment renames that the title-only RENAMES table can't express.
#  - "Music Videos" airs twice under one feed title: a ~1 PM afternoon block and a
#    ~11:25-11:30 PM late-night block (2x/week). Split them by local start hour.
# ("The Late Shift" keeps its feed title; its description is handled via FIXED_DESC.)
# Feed start attr looks like "20260927131000 -0400"; digits [8:10] are the local hour.
# Some Eel-feed titles arrive in BLOCK CAPITALS ("CRAPSTON VILLAS", "RENO 911!").
# Title-case them so they match the guide, renames and the rest of the grid.
_KEEP_CAPS = {"TV", "MTV", "USA", "UK", "US", "NYPD", "CSI", "SNL", "UFO", "BBC", "ITV", "ABC", "NBC",
              "CBS", "WWE", "WWF", "DC", "II", "III", "IV", "VI", "VII", "VIII", "IX", "XL", "AM", "PM", "DJ",
              "FLCL"}
_SMALL = {"a", "an", "and", "the", "of", "in", "on", "at", "to", "for", "or", "but", "nor", "vs", "vs.", "by", "with"}
def _decap(title):
    letters = re.sub(r"[^A-Za-z]", "", title or "")
    if len(letters) < 4 or letters != letters.upper():
        return title                                   # not shouting -> leave alone
    words = title.split(" "); out = []
    for i, w in enumerate(words):
        core = re.sub(r"[^A-Za-z0-9']", "", w)
        stem = re.sub(r"'S$", "", core.upper()).replace("'", "")
        if stem in _KEEP_CAPS or re.search(r"\d", core):
            out.append(re.sub(r"'S\b", "'s", w)); continue     # MTV'S -> MTV's
        lw = w.lower()
        if 0 < i < len(words) - 1 and lw in _SMALL:
            out.append(lw); continue
        # capitalise each hyphen/slash part: SPIDER-MAN -> Spider-Man; IT'S -> It's
        out.append(re.sub(r"[A-Za-z]+(?:'[A-Za-z]+)?", lambda m: m.group(0)[0].upper() + m.group(0)[1:].lower(), lw))
    return " ".join(out)

def _eel_segment_rename(title, start, channel=None):
    # Fizz's nightly classic-shorts block is titled just "Cartoons" in the feed.
    if channel == "fizz" and title == "Cartoons":
        return "Fizz Cartoons"
    # Nov 2026 grid: Eel's video blocks got their own feed titles.
    if title == "Morning Videos":
        return "The Desk Jockey"
    if title == "Afternoon Videos":
        return "The Break Room"
    # Nov 13 2026 grid: Toon Diggity split its morning shorts into two blocks.
    if channel == "toon-diggity" and title in ("Early Morning Shuffle", "Morning Shuffle"):
        return "Breakfast Shorts"
    if channel == "toon-diggity" and title == "Late Morning Shuffle":
        return "Technicolor Toybox"
    if channel == "toon-diggity" and title == "Evening Shuffle":     # Dec 2026: 6:30-7:30 PM (old Afternoon Shuffle slot)
        return "Streetlight Shorts"
    # Nov 26 2026 eToons grid: studio segments (blurbs in FIXED_DESC).
    if channel == "toon-diggity" and title == "Terry Toons":
        return "Terrytoons"
    if channel == "toon-diggity" and title == "Looney Tunes":
        return "Merrie Melodies Matinee"
    if channel == "eel-channel" and title == "Looney Tunes":         # Dec 2026: Eel's evening Looney Tunes block
        return "Acme After Hours"
    if title == "Music Videos":
        try:
            hr = int((start or "")[8:10])
        except ValueError:
            hr = 13                      # unparsable -> treat as the afternoon block
        return "The Break Room" if 10 <= hr < 18 else "Nightwave"
    return title

# Renamed titles that should NOT carry the source's trailing (YYYY)
DROP_YEAR = {"Batman: The Animated Series"}

# Feed "T<series><ep>" codes read as season+episode ("T225 Tenchi Universe" -> S02 E25), but the
# leading digit is the FRANCHISE series (Tenchi Universe = Tenchi's 2nd TV series, 26 eps, one
# season). Remap that season per show: {show: {feed_season: real_season}}.
SEASON_REMAP = {
    "Tenchi Universe": {2: 1},
}

# ── Tenchi Universe (Wikipedia list of episodes) ─────────────────────────────
# The feed codes it "T2NN Tenchi Universe" (franchise series 2, episode NN = absolute 1-26).
# Shown per arc, as Taqi wants: "Tenchi Universe - <Arc>" + episode name; ONE season (S01 E01-E26),
#   only the arc in the title changes: 1-10 Earth Adventure, 11-13 Time and Space Adventures, 14-26 Space Adventure.
# Names + synopses straight from Wikipedia; no metadata lookups for this show.
TENCHI_UNIVERSE = [  # index = absolute episode - 1: (arc, season, episode, name, synopsis)
    ('Earth Adventure', 1, 1, 'No Need for Discussions!',
     'Pursued by Galaxy Police Detective Mihoshi, Ryoko crash lands on Earth and interjects herself into the lives of the Masaki family, particularly the teenage son Tenchi.'),
    ('Earth Adventure', 1, 2, 'No Need for a Princess!',
     'Mihoshi activates a distress signal, to which Princess Ayeka responds. Rivalries between Ryoko and Ayeka ignite and all wind up stuck on Earth.'),
    ('Earth Adventure', 1, 3, 'No Need for Worries!',
     'Sasami goes in search of her older sister Ayeka and is caught up in the growing and conflicting household.'),
    ('Earth Adventure', 1, 4, 'No Need for Monsters!',
     'During local festivities, Ryoko becomes fascinated with the legend about a monster entombed in a cave shrine. Conflicts with Ayeka ensue and the monster is revealed to be Washu, a mad scientist.'),
    ('Earth Adventure', 1, 5, 'No Need for Partners!',
     'Kiyone gleefully celebrates the "passing" of her mismatched partner Mihoshi until superiors ask her to investigate the possibility that Mihoshi might be alive on the isolated planet Earth.'),
    ('Earth Adventure', 1, 6, 'No Need for Resident Officers!',
     "Mihoshi and Kiyone are reassigned to Earth, much to Kiyone's chagrin. Having to adjust to the high cost of living, both take a series of part-time jobs while still being on-call for galaxy police emergencies."),
    ('Earth Adventure', 1, 7, 'No Need for a Carnival!',
     'The extraterrestrial group participates at all levels when festivities are held at the Masaki Shrine.'),
    ('Earth Adventure', 1, 8, 'No Need for a Genius!',
     'Washu is determined to get back in the game with a series of inventions, starting with a mecha clone of herself; plans go awry when Mihoshi gets involved.'),
    ('Earth Adventure', 1, 9, 'No Need for Memories!',
     "A winter snowfall elicits various responses from the household, culminating in the annual observation of the death of Tenchi's mother."),
    ('Earth Adventure', 1, 10, 'No Need for an Arch Rival!',
     'Bounty hunter Nagi catches up with Ryoko and kidnaps Tenchi to lure her away from the safety of the group.'),
    ('Time and Space Adventures', 1, 11, 'Time and Space Adventures: Part 1',
     "Washu invents a machine capable of generating alternative realities to the specifics of the user. Curious and competing members of the extraterrestrial group overwhelm the machine and disappear into the new realities. In the First Part, the group participates in Ayeka's world in Heian period Japan where she and Tenchi are arranged to be married only after he defeats the Rashomon who is Ryoko."),
    ('Time and Space Adventures', 1, 12, 'Time and Space Adventures: Part 2',
     "Washu continues repairs and attempts to bring them back by eliminating worlds one at a time. In the second part, Kiyone imagines life as a drifter in a local inn after an abrupt career change. In Sasami's world, she becomes a magical girl heroine who interjects herself in the high school love triangle of Ayeka, Tenchi, and Ryoko."),
    ('Time and Space Adventures', 1, 13, 'Time and Space Adventures: Part 3',
     "Repairs and rescue by Washu are almost complete. In Mihoshi's world, she is a housewife married to Tenchi, while Ayeka and Ryoko are her critical sister-in-law and flirting neighbor, respectively. In Ryoko's world, Tenchi and she are Bonnie and Clyde characters on the run from FBI Agents Kiyone and Mihoshi."),
    ('Space Adventure', 1, 14, 'No Need for a Rebellion!',
     'Incredible events within the Jurai monarchy result in the arrest of Princess Ayeka, Sasami, and Ryoko by royal guards and Kiyone and Mihoshi are recalled to Galaxy Police headquarters. The Masaki family, Washu, and Ryo-ohki launch a rescue mission.'),
    ('Space Adventure', 1, 15, 'No Need for an Escape!',
     'The Masaki family, Washu, and now Mihoshi and Kiyone help the captives escape from Galaxy Police Headquarters.'),
    ('Space Adventure', 1, 16, 'No Need for Hiding!',
     'Determined to get to Jurai and low on resources, the group opens a bar with themselves as bartenders and hostesses. Nagi drops in determined to capture Ryoko.'),
    ('Space Adventure', 1, 17, 'No Need for Hunger!',
     'A combination of engine troubles and low supplies strands the group without any food. Ryoko takes last of the cash on hand and vows to return with food.'),
    ('Space Adventure', 1, 18, 'No Need for a Ghost!',
     "The group's space ship inexplicably breaks down in an unusual area of space. After encountering an abandoned passenger ship, Sasami disappears following an ethereal young girl."),
    ('Space Adventure', 1, 19, 'No Need for Runaways!',
     "The group's space ship is hijacked by juvenile delinquents during a rest stop."),
    ('Space Adventure', 1, 20, 'No Need for Swimsuits!',
     "Again low on cash, the group sets up a snack shop and takes part-time jobs on a beach resort. Rivalries ignite again during a swimsuit competition and are further exacerbated by Nagi's participation."),
    ('Space Adventure', 1, 21, 'No Need for a Checkpoint!',
     'To get to Jurai, the group attempt to cross a necessary checkpoint disguised as members of a school field trip.'),
    ('Space Adventure', 1, 22, 'No Need for Knights!',
     "The group inadvertently crash lands on a mysterious property within the Jurai galaxy at Grandfather Katsuhito's request. Such esoteric knowledge becomes a revelation about the Masaki family and grandfather enlists the help of fabled knights to restore the monarchy."),
    ('Space Adventure', 1, 23, 'No Need for Karma!',
     "Katsuhito recounts the enmity between himself and Kagato, who is trying to usurp Katsuhito's legitimate position within the Jurai monarchy. They confront one another and Ayeka is kidnapped."),
    ('Space Adventure', 1, 24, 'No Need for Ryoko!',
     'Motivated to rescue Ayeka and stop Kagato, the group initiates an assault on the Jurai Palace. Ryoko takes the lead in a diversionary plan against Jurai forces.'),
    ('Space Adventure', 1, 25, 'No Need for a Showdown!',
     'Tenchi and the fabled knights battle their way to the throne room, culminating in a face-off between Kagato and himself.'),
    ('Space Adventure', 1, 26, 'No Need for a Conclusion!',
     'In an epilogue, Tenchi discusses the fate of most of the group, all of whom have their reputations restored or rewarded. Despite such acknowledgements, all become fond of their experience on Earth and return to the Masaki household.'),
]

# ── Storm Hawks (Toonami Wiki: names + synopses for all 52; "(Part N)" -> ": Part N") ──
STORM_HAWKS = [  # index = absolute episode - 1 (feed: "Storm Hawks 47" = S02 E21): (season, ep, name, desc)
    (1, 1, 'Age of Heroes: Part 1', 'Young Sky Knight Aerrow and his squadron, the Storm Hawks, get their first taste of battle when the sinister Master Cyclonis sends the dread Dark Ace to steal the most powerful crystal in the Atmos: the Aurora Stone.'),
    (1, 2, 'Age of Heroes: Part 2', 'Having lost the Aurora Stone to the cunning Dark Ace, The Storm Hawks mount a daring mission, sneaking into the very heart of the evil empire of Cyclonia to take the powerful crystal back.'),
    (1, 3, 'Gale Force Winds', "The Storm Hawks promise an old Sky Knight they'll rescue his granddaughter Dove, a prisoner in the clutches of Cyclonia. But when they sneak inside the Smelters of Terra Gale for the mission, they find Dove is anything but a damsel in distress."),
    (1, 4, 'The Code', 'Competing against the strict and proper Rex Guardians for a powerful Phoenix Crystal, the Storm Hawks set out to prove that old-fashioned rules belong in the history books – not in the skies of battle. to take the powerful crystal back.'),
    (1, 5, 'Tranquility Now', "Finn’s accidentally lost Junko's prized Knuckle Busters! Junko’s just not the same without them, which means Finn better find a replacement, and quick, or the Storm Hawks’ mission to stop Ravess and Snipe is doomed."),
    (1, 6, 'Best Friends Forever', 'Piper becomes fast friends with an alluring stranger named Lark, but as the Storm Hawks soon find out, there is more to their guest than meets the eye. When Piper uncovers the true identify of her new best friend, she finds herself in the battle of a lifetime.'),
    (1, 7, 'The Black Gorge', 'The Storm Hawks are stranded in the dreaded Black Gorge, from which no airship has ever returned. Now the only one who can lead them through the unspeakable dangers to recharge their power crystal is Stork!'),
    (1, 8, 'Absolute Power', "While Aerrow goes off on a super-secret mission with Starling, Finn is left in charge of the Condor. Now it's tough to tell who's in more danger, Aerrow and Starling against Repton and his Raptors, or the rest of the team with a power-mad Finn calling the shots."),
    (1, 9, 'Velocity', 'Every year dozens of Sky Knights go head to head in a treacherous bike race across Terra Saharr, competing to win a rare and powerful Velocity amulet. The adrenaline-fuelled run should give Aerrow a chance to show his stuff, but all bets are off when a mysterious masked rider shows up and plays by his own rules.'),
    (1, 10, 'Fire and Ice', 'Repton and his cronies decide to heat things up on the icy Terra Blizzaris. But even working together with the wild and crazy Absolute Zeroes, the Storm Hawks may be headed for a meltdown.'),
    (1, 11, 'King For a Day', "Finn is declared the long lost hero of Terra Vapos. Naturally he's loving every minute of it. But when he's expected to actually save them from a sinister foe, Finn learns being the Chosen One isn't all it's cracked up to be."),
    (1, 12, 'Terra Deep', "Jagged rocks and thick clouds surround them, villainous Murk Raiders are on their tail and an entire Cyclonian fleet waits for them beyond. The Storm Hawks have to fly silent and fly quick if they're going to survive Terra Deep."),
    (1, 13, 'Storm Warning', "Piper pretends to quit the team to teach the boys a lesson, but it's going to take everyone working together to stop Ravess and her dangerous plan to shut down the Storm Hawks for good."),
    (1, 14, 'A Little Trouble', "Everyone's worried when Junko agrees to look after a baby Wallop for the day. But when the Storm Hawks set out on a mission to bring construction on Snipe's new mega-ship to a standstill, what starts as a simple favor turns out to be an adventure in babysitting… of giant proportions!"),
    (1, 15, 'Thunder Run', "It's a race against the clock for the Storm Hawks! If they can't bring back a mysterious treasure from the other end of Atmos by sundown, a gangster known as The Colonel is going to have Junko for lunch! To give the Condor an extra burst of speed, Finn nabs a Velocity crystal off of a couple of Raptors. But will it be enough now that Repton's on their tail too?"),
    (1, 16, 'Escape', 'Aerrow and Radarr make a break from the escape-proof prison on Terra Zartacla. With jail warden Mr. Moss on their tail, our two heroes set out to prove anything’s possible when you’re a Storm Hawk! Using every trick in the book, the two try to outsmart their jailers and survive the dangerous jungle. But will it be enough to get them to freedom?'),
    (1, 17, 'Forbidden City', 'A double-crossing explorer has found a way inside the ancient Forbidden City, which means Snipe will get his hands on the treasure, unless the Storm Hawks can get there first. Of course they’ll have to brave a lot of dangerous traps and confusing riddles on the way in. The test is on: is Stork really prepared for anything?'),
    (1, 18, 'Leviathan', 'The Condor has been swallowed whole by a giant sky creature, with Radarr inside! The terrified locals are no help at all, so the Storm Hawks will have to set out with nothing but their skimmers and their brains to hunt down the monster, and save their ship and their friend.'),
    (1, 19, 'InFinnity', 'One Finn is plenty, but an entire Condor-full? That’s what happens when Finn accidentally sets off a crystal that creates dozens of brand new Finns, each one exactly like the next. But when Snipe gets his hands on it, the Storm Hawks quickly put those Finns to work against a growing army of Snipes!'),
    (1, 20, 'Terra Neon', 'The Storm Hawks are sharing the spotlight on glitzy Terra Neon – but not by choice. Two evil producers have taken the Terra captive and are forcing everyone to audition for their next big show. And unless they can find a star, it’s curtains!'),
    (1, 21, 'The Storm Hawks Seven', 'Starling joins the Storm Hawks for a daring mission to take back a tiny terra from the Cyclonians. Though it may seem like a harmless chunk of rock, Ravess is using the terra to house her evil sonic blaster, big enough to take out an entire airship! Unless Starling and the Hawks can find a way to work together, Ravess is going to control the skies!'),
    (1, 22, 'Talon Academy', 'Being a Cyclonian isn’t as cool as they make it sound – and Aerrow, Radarr and Piper are determined to prove that to the kids at a Talon training academy. Sneaking inside as students, the Hawks quickly turn the training ground into a battle ground and overthrow the staff. Now they’ve got to teach headmaster Snipe a lesson!'),
    (1, 23, "Siren's Song", "Trapped in The Great Expanse, the Storm Hawks face a new foe: a mysterious Sky Siren and her dangerous power – she can make them see whatever she wants them to. They'll have to outsmart her if they want to escape a giant sucking whirlpool, and that means resisting the things they each want the very most."),
    (1, 24, 'Calling All Domos', 'There’s trouble again on Terra Vapos, and since Finn saved them once before, he’s called back to Domo duty. But with the rest of the Hawks dealing with Junko’s wallop-sized toothache, Finn only has Stork to back him up. But will that be enough against the scary pirates known as The Murk Raiders?'),
    (1, 25, 'The Lesson', 'The Talons have somehow become supercharged, and unless an unusual sky-fu master can whip the Storm Hawks into shape, they’re looking at a major defeat. Only question is, are any of these strange lessons helping?'),
    (1, 26, "Dude, Where's My Condor?", 'On a whim, the Storm Hawks trade in the Condor. But by the time they realize their mistake, their beloved ship has a new owner: a frightening gangster known as The Colonel! Aerrow and the Hawks have got to get it back! But they’d better hurry – the Condor will never survive what the Colonel has planned!'),
    (2, 1, 'The Masked Masher', 'To get inside Cyclonia during its “Ultimate Warrior Championships,” the Storm Hawks enter Junko as one of the colorful competitors. Things quickly get out of hand – especially when Junko gets a little too much into character.'),
    (2, 2, "Atmos' Most Wanted", 'Thieves are on the loose, and all clues seem to point to the Storm Hawks as the culprits! Clearing your good name isn’t easy when you’re Atmos’ most wanted!'),
    (2, 3, 'Stratosphere', 'The space race is on, and Cyclonia has a head start. After discovering Ravess is commanding a battle platform high in the Stratosphere, the Storm Hawks must go higher, faster and farther than ever before to stop her.'),
    (2, 4, 'The Last Stand', 'Stuck in the unforgiving Wastelands, the Storm Hawks must fend off an old Cyclonian rival bent on revenge. Meanwhile, Junko hopes to impress the tough as nails Wallop miners they went there to rescue.'),
    (2, 5, 'Life with Lugey', 'Stork and Leugey get stuck together when Stork swallows a Gravatron Crystal. Now the Storm Hawks must find a way to get the two unstuck without Repton finding out.'),
    (2, 6, 'What Got Into Finn?', "The Storm Hawks have to deliver a weird container and are told not to open it, but Finn's curiosity gets the better of him and he opens the container, which shoots out a weird gas that turns Finn into a monster. Stork creates a cure, but gets a little carried away trying to get Finn to take it."),
    (2, 7, 'Royal Twist', "Piper meets a princess who looks exactly like her. The princess wants some adventure in her life, so she switches places with Piper and joins the Storm Hawks. Meanwhile, Piper gets into trouble when the princess' kingdom is invaded by a group of creatures known as the Nightcrawlers."),
    (2, 8, 'Second Chances', "Carver, the former Sky Knight, claims that he has reformed and wants to join the Storm Hawks. The Storm Hawks really believe that Carver has changed, except for Aerrow, who thinks that Carver hasn't changed one bit."),
    (2, 9, 'Radarr Love', 'While on a trip to Terra Neon, the Storm Hawks accidentally leave Radarr at a rest stop. Now Radarr must find a way to get back to the Condor while avoiding Cyclonians and a chicken that has a crush on him.'),
    (2, 10, "Scout's Honor", 'As part of volunteer work, Stork takes a group of young Merb scouts on a camping trip. However things go totally wrong when Stork and the scouts land on the wrong terra, which is full of vicious creatures. They also have a run in with Snipe, who is testing a new weapon of his.'),
    (2, 11, "Sky's End", "The Storm Hawks end up at Sky's End, an uncharted part of Atmos which is believed to be home to dragons. They meet a group of young dragons and try to protect them from the Murk Raiders who want to slay them."),
    (2, 12, 'Five Days', 'After winding up in a body cast, Aerrow must spend five days in bed while his wounds heal. This proves to be difficult when Master Cyclonis invades the Condor.'),
    (2, 13, 'Energy Crisis', "The Dark Ace stumbles upon a powerful suit of armor that is powered by crystals. He goes on a power hungry rampage, sucking up every crystal he can find and it's up to the Storm Hawks to stop him."),
    (2, 14, 'Dark Waters', "The Storm Hawks head to Terra Aquanos to rescue the Neck Deeps who are trapped underwater. While looking for them, the Strom Hawks are attacked by a bunch of unknown sea monsters and must find a way to get rid of them before they become the monsters' next meal."),
    (2, 15, 'Number One Fan', 'The Storm Hawks meet a young kid named Noob who claims to be their biggest fan. He asks for a tour of the Condor and the Storm Hawks agree, thinking nothing can go wrong. That is until Noob causes a lot of trouble for them and they try to get rid of him without hurting his feelings.'),
    (2, 16, 'A Colonel of Truth', 'As part of the gangster code, the Colonel becomes the Storm Hawks servant after they save his pet. The Storm Hawks make him do a bunch of nice things like do community service and give away some of his money to poor people.'),
    (2, 17, 'Shipwrecked', 'The Storm Hawks get stranded on Terra Tropika due to a giant tidal wave and try to figure out how to survive on the island. Meanwhile, Stork has to deal with a group of natives who want to make a meal out of him and think that the Condor is their god.'),
    (2, 18, 'Power Grab', "While Master Cyclonis is off on a mission, Ravess is put in charge of Cyclonia. But Ravess lets all the power go to her head which angers Snipe, who declares mutiny on his sister and becomes the new person in charge. However he also becomes power hungry and orders everyone to shoot anything that comes near Cyclonia. However, the Raptors fly close by and aren't happy getting shot at."),
    (2, 19, 'Home Movie Night', 'The Storm Hawks gather together to spend a night in the Condor watching their home movies. Each of the Storm Hawks members get a chance to show a video about themselves.'),
    (2, 20, 'Origins', 'This episode serves as a prequel to the series. In this special flashback episode, we are shown what Aerrow and his friends were like before they became the Storm Hawks.'),
    (2, 21, 'The Ultra Dudes', 'While on a Western-style terra, Finn scares away a bandit and becomes the new hero of the town. He even creates his own squad known as the Ultra Dudes, which might come in handy when the bandit returns with his own squad, the Murk Raiders. Meanwhile, the other Storm Hawks learn more about the gate that Master Cyclonis is looking for.'),
    (2, 22, 'A Wallop for All Season', "Junko goes back to his home terra to find out that the chief has decided to sign a treaty with the Cyclonians. When he can't convince the chief that the Cyclonians are evil, Junko challenges the chief to a battle to try and reason with him."),
    (2, 23, 'Payback', "The Storm Hawks are scattered all around Atmos after Repton destroys the Condor. Aerrow meets up with Arygyn and the three guardians; Finn lands on a garbage truck owned by the Blizzarians; Piper ends up on Gundstaff's terra, who helps her get back to her friends; and Junko meets a group of wrestlers who help him fight a bunch of Cyclonians. Finally, Stork goes after Repton to make him pay for destroying the Condor."),
    (2, 24, 'The Key', 'While reconstruction of the Condor gets underway with countless volunteers, Aerrow and Piper try to stop Master Cyclonis and the Dark Ace from finding the oracle stone which is the key to opening the far side door.'),
    (2, 25, 'Cyclonia Rising: Part 1', 'Master Cyclonis arms her Nightcrawlers with new crystal technology from the far side and plans to take over Atmos. Meanwhile, Piper has trouble with her new binding power and fears that if she uses it too much, it will make her evil.'),
    (2, 26, 'Cyclonia Rising: Part 2', 'In only 6 weeks, Master Cyclonis has taken over all of Atmos and has captured all of the Sky Knights. Only the Storm Hawks remain and they must find a way to stop Master Cyclonis once and for all.'),
]

# ── 1000 Ways to Die (Wikipedia: episode title + summary, matched by title; S/E stays the feed's) ──
WAYS_TO_DIE_1000 = {  # _guide_norm(title) -> (Wikipedia title, Wikipedia summary)
    'lifewillkillyou': ('Life Will Kill You', "A gun enthusiast meets his end with a rattlesnake; a young woman's sex life ends prematurely; and a bug collector suffers a fatal bite from a black widow."),
    'hardliveseasydeaths': ('Hard Lives, Easy Deaths', "A meat packer impregnates his employer's granddaughter and later meets his end in a mysteriously locked freezer; three friends learn the perils of scuba diving and flying on the same day; two brothers feud over land until one seeks revenge through a witch doctor's poison, only to fall victim himself; and a man wearing a homemade merman costume attempts to swim with fish but drowns instead."),
    'deathovereasy': ('Death Over Easy', "A smoker gets burned; a beautiful dreamer can't wake up; an inmate is caught in a deadly wire; costumed freaks go wild; a pool shark bites off more than he can swallow; and a peeping pervert finds himself in the ultimate night shack."),
    'unforcederrors': ('Unforced Errors', "A lawyer falls; a wood chipper develops a taste for manly appetites; two reckless co-eds find life a gas; a Texan's alluring wife gives him an itchy surprise; a sword swallower ends up choking on his own act; and a sex addict decides to go organic."),
    'deadanddeader': ('Dead and Deader', 'A junkie addicted to pain; a man who prefers women to toilets; a gun lover who learns the hard way; a drinker who lets the liquor hit his liver; a javelin enthusiast who gets skewered; and a man who gets rubbered out.'),
    'deathgetsbusy': ('Death Gets Busy', 'A man with anger issues meets his end after falling into a vat of acid while attacking his former boss; a bulimic supermodel dies following an uncontrollable binge; and a pornography addict is impaled when an overinflated tire explodes.'),
    'thelightersideofdeath': ('The Lighter Side of Death', "A farmhand lands in trouble with the farmer's daughter; raw snails serve up a nasty surprise; and a magician finally bites the bullet."),
    'thegoodthebadandthedead': ('The Good, The Bad, and the Dead', 'A paranoid survivalist crosses paths with a snake; a shoplifter dives into a dumpster and ends up getting trashed; and a cute girl catches a big one - right down her throat.'),
    'deathbenotstupid': ('Death Be Not Stupid', "A biker downs gasoline; a couple meet their end after making love; a narcoleptic dozes off on the job; a woman's tapeworm diet eats her alive; paintball pranksters meet a fatal blow; and an anxious electrician tries fishing with electricity, and gets the shock of his life."),
    'cureforthecommondeathparti': ('Cure for the Common Death, Part I', 'A redneck meets a fatal end while celebrating the Fourth of July; a man with a taste for metal takes his cravings too far; a pair of heavy metal fans learn the deadly side of headbanging; radium-painted workers glow for fun; two metal fans snort fire ants; and a diver who survives a tank failure is blown apart.'),
    'deathausersmanual': ("Death: A User's Manual", "An overeater goes belly up; a bodybuilder juiced and loses; a young woman texts herself - to death; a golfer has a 'rough' round; a car thief gets left hanging; and a drunk clown pops his own balloon."),
    'iseedeadpeopleandtheyrecrackingmeup': ("I See Dead People (And They're Cracking Me Up)", 'A fatal colonic; a delayed death; and a hot dog thief meets his end.'),
    'deathonarrival': ('Death on Arrival', "A woman's breast implants explode mid-flight; and marijuana and a forklift end a young man's life."),
    'deathbites': ('Death Bites!', 'A chubby chaser lands big; a frat boy suffers frat burn; a fiddler hits a sour note; an ex-con gets exterminated; a French maid dusts her boss; mobsters lose face; and a limp lover goes down hard.'),
    'upwithdeath': ('Up With Death', 'A hot nurse strips down; two trippers get needled; a biker chick goes down; a necrophiliac gets a final nail; a holdup ends in a mix-up; a hockey fight turns bloody; and a raccoon lover gets smitten and bitten.'),
    'puttingahappyfaceondeath': ('Putting a Happy Face on Death', 'A thief hides in a car wash with deadly consequences; and a man cheating at a cockfight is killed by his own rooster.'),
    'bringinginthedead': ('Bringing in the Dead', 'A rapist makes a fatal mistake on a cross-dressing boxer; and hula and belly dancing turn deadly.'),
    'gratefullydead': ('Gratefully Dead', 'An anal compulsive turns repulsive; a purse snatcher takes a tumble; a weightlifter loses his grip; a young goth gets exorcised; a smoker gets smoked; two dopes do themselves (in); and a cow lover gets milked.'),
    'comeongetdeathy': ('Come On, Get Deathy', 'A bliss seeker gets tanked; a little person swallows a harp; a mean hubby goes over the edge; a guitarist gets unplugged; a foolhardy thief breaks his numb-skull; a gold digger digs her own grave; and a spurned lover gets trashed.'),
    'deathwatch': ('Death Watch', 'Hot cheerleaders get buzzed; a B-52 goes down in flames; a speed freak blows his mind; a cat hater gets his head handed to him; a health nut gets ratted out; and a golfing couple suffers some bad fore play.'),
    'wakingupdead': ('Waking Up Dead', 'An acupuncture patient misses the point; a construction worker takes a deadly bathroom break; a stowaway gets his ass-sets frozen; a nagging housewife blows her own fuse; and a cheating gambler gets squeezed.'),
    'youredeadlol': ("You're Dead! LOL!", 'The Samurai Death Squad loses a member; a moron gets smoked by cigarettes; a remote glider backfires; a rejected boyfriend faces rejection; a dog walker gets hounded to death; and a biker sparks a riot.'),
    'deadtorights': ('Dead to Rights', 'A man with anger issues dies three ways at once; and death results when a teen purse snatcher meets an elderly taekwondo master.'),
    'deadondead': ('Dead on Dead', 'Two drug smugglers get in hot water in the South Pacific; and the CIA zaps a terrorist with a gamma ray gun.'),
    'deathonastick': ('Death on a Stick', 'A peeper takes a bath; a pool hopper goes belly-up; three soldiers get blown up; a gigolo gums up; a bachelorette takes a mouthful; a monk tangles with a donkey; and a boy band hits rock bottom.'),
    'puttingasmileyfaceondeath': ('Putting A Smiley Face On Death', 'A liposuction among friends goes wrong; a crude boss takes a leak and bleeds out; a proctologist gets rear-ended; a line-crossing Viking gets split open; a waiter makes a fatal mistake; a woman grabs attention, but bolts too fast; and a hippie gets road killed.'),
    'stupidisasstupiddies': ('Stupid is as Stupid Dies', 'A meth maker loses face; a nudist follows a deadly diet; a sorority girl swallows too much; a survivalist gets the hook; a spider topples a stud; a half-naked football fan gets freeze-framed; and two thrill-seekers lose their heads over piercings.'),
    'deadwrongs': ('Dead Wrongs', 'Two con men get blown away; a sushi chef becomes the butt of the joke; and porn addiction turns deadly.'),
    'fataldistractions': ('Fatal Distractions', 'A drug runner gets a heads up; two stoners get bonged; a glutton goes belly up; a man-baby gets timed out; a nature hater gets turtle waxed; a woman gets down and dirty; and a man-hater gets feminated.'),
    'theendisweird': ('The End is Weird', "A robot maker meets his maker; an exhibitionist goes down in public; Houdini's final escape; a vomit lover gets chunked; a prankster gets pranked; a B-baller finds only death; and a Hollywood star gets drained."),
    'hurryupanddie': ('Hurry Up and Die', 'An organ donor loses a heart; someone gets swept away; trailer trashed; nymphos run wild; a wrestler hits the mat; a mailman goes postal; and a rocker gets high.'),
    'deathputsonaduncecap': ('Death Puts on a Dunce Cap', 'Eating a live octopus; multiple orgasms; a hunter becomes the hunted; a soccer fan gets blown away; a beauty loses her face; and drug addicts get their heads cracked.'),
    'youngdumbandfullofdeath': ('Young, Dumb and Full of Death', 'A salesman sells out; a cokehead gets nosed out; a phony preacher sees the light; a peeper gets hammered; a skateboarder face-plants; a corporate trainer takes a fall; and a dummy gets offed in the woods.'),
    'todaysmenudeepfrieddeath': ("Today's Menu: Deep Fried Death", "Death in the '70s; a thief bites his tongue; a groupie falls for a snake; a juicer gets juiced; Typhoid Mary goes down; a mean girl gets a chubby bunny; and a biker craps out."),
    'cureforthecommondeathpartii': ('Cure for the Common Death, Part II', 'A low rider is crushed; a dummy meets nunchucks; Bigfoot gets the boot; a bikini girl swallows trouble; and a jockey gets tossed.'),
    'suddendeath': ('Sudden Death', 'A Japanese rocker dies onstage; prison escape blows up; a scorned roommate gets revenge; a vain dancer bites the dust; clueless terrorists melt down; a foolish hard hat falls; and a tall man squeezed out in Medieval England.'),
    'dyingtotellthestory': ('Dying to Tell the Story', "A couple gets antsy on safari; a braggart's new truck turns on him; a surfer is board to death; and a chess master meets his match."),
    'ifyouredeadleaveamessageandwellgetbacktoyou': ("If You're Dead - Leave a Message and We'll Get Back to You", "A hat maker doesn't make it; a tech geek gets uninstalled; a wannabe hip-hop queen gets butted out; a carjacker gets jacked off; a pretend gangbanger gets body-slammed; a scam artist's plan gets crushed; and an agro dad gets blanked."),
    'theoneaboutdumbpeopledying': ('The One About Dumb People Dying', 'A crossdresser "wets" the bed; a gymnast makes a killer move; a greedy crematorium worker explodes; a man drinking liquid cocaine gets a deadly kick; a stewardess is in over her head; a taxidermist gets squirrely; and a pumpkin thief takes theft to the heart.'),
    'gettingarisefromthedead': ('Getting a Rise from the Dead', 'A sign spinner spins out; a recipe thief gets her goose cooked; cloud seeding turns rocky; a tobacco chewer gets chewed out; a mob hit goes awry; a corporate spy hits the fan; and a mad scientist gets reanimated.'),
    'readyornotherecomesdeath': ('Ready or Not, Here Comes Death', 'A Japanese game show contestant gets deep-sixed; a free runner runs out of time; a mean caretaker gets pickled; a stripper with big boobies meets her end; a softballer busts a gut; a murderer busts out of the nut house; and two hunters get dogged.'),
    'graveerrors': ('Grave Errors', "A hairdresser swallows too many 'leg spreaders'; Katrina looters get a shock; 1920s pipe-hitting homeboys; a fake doctor meets a leper; a mistress loses face; and a cell phone user gets disconnected."),
    'killingthemsoftly': ('Killing Them Softly', 'An email scammer gets deleted; a hot co-ed flunks out; a grave robber digs his own grave; a warlord snorts crystal death; a couple screws themselves to death mid-air; two losers suck and blow up; and an old Nazi meets an old bullet.'),
    'betterthemthanus': ('Better Them Than Us', 'A millionaire bottoms out; a Russian pimp struggles; gang bangers play doctor; a pyromaniac gets burned; an ice cream man gets iced; a bad actor loses a hand; and a Greek meets his brass.'),
    'deadbeforetheyknowit': ('Dead Before They Know It', 'Death crashes a terrorist wedding; a big box squashes small heads; a self-blood transfusion goes wrong; a gangster spills his guts; a French killer loses his head; and a very bad Santa gets iced.'),
    'stupidisasdeathdoes': ('Stupid Is as Death Does', 'A deadbeat dad goes through the roof; a stump lover gets eyeballed; a drinking game turns deadly; a dummy goes from spying to dying; a gamer gets pwned; a mover stops moving; and a poser artist explodes onto the scene.'),
    'thatsmisterdeath': ('That\'s "Mister Death', 'A jersey chaser gets plugged; OCD stands for "of course (you\'re) dead"; a terrorist eats himself to death; an animal abuser gets dog-boned; a massage parlor patron meets an unhappy end; two inmates lynch themselves; and a bank robber loses his head.'),
    'deaththenewblack': ('Death, the New Black', 'A disco king hits the floor; a sauna contest goes gaseous; an upskirting perv gets busted; a meathead blows himself (up); a pot farmer gets munchied; a football coach splits his uprights; and a drunk heckler gets fleshed out.'),
    'deathbealadytonight': ('Death Be a Lady Tonight', 'An annoying guy gets cut down; a stalker gets smoked out; a football fanatic goes down in a barfight; a drug addict gets crushed; and a tomb raider goes batty.'),
    'todaysspecialdeath': ("Today's Special: Death", "A hot welder goes down on the job; an unfaithful wife can't cheat death; a '20s gangster gets steamed; and a mother-in-law from hell goes back."),
    'eatpraydie': ('Eat, Pray, Die', 'A medieval German gets stoned; a bachelor gets butted out; a con man guru flames out; a dog hater gets boned; and a juvenile delinquent hates Farmville.'),
    'waitdonttellmeyouredead': ("Wait, Don't Tell Me? You're Dead!", "A neo-Nazi opens a can of whoop-ass; a prankster's joke backfires; a voyeur gets fooled; a stalker gets shafted; and an epileptic stripper goes lights out."),
    'deaththegiftthatlastsforever': ('Death - The Gift That Lasts Forever', "A cheatin' hubby gets eaten by a bear; an old pervert sex-plodes; a bride goes down at the altar; a package thief meets an anthrax surprise; an insomniac hits and runs; a bearded hipster drowns; and a drunk worker's pants explode."),
    'deathonesizefitsall': ('Death: One Size Fits All', 'A fake handicapped man gets his comeuppance; a con man is frozen; a female wrestler goes down; a driving teacher loses control; and a mine foreman explodes.'),
    'deathbyrequest': ('Death by Request', '1000 Ways to Die presents a new award show... "The Deathies", featuring selected deaths: Sexiest Death: "Washed and Fried" ( Winner ) "Blood Bath & Beyond" (Runner-Up A) "Gum\'s The Word" (Runner-Up B) Historical Death: "Back Stabbed" ( Winner ) "Vike-O-Done" (Runner-Up A) "My Big Fat Greek Death" (Runner-Up B) Death During Sex: "Ass Phyxiated" ( Winner ) "Gasketballed" (Runner-Up A) "Orspasm" (Runner-Up B) Cosmic Karma: "Steward-death" ( Winner ) "Dead Meat-eorite" (Runner-Up A) "Road Killed" (Runner-Up B) Worst Pervert: "Vom-ate-dead" ( Winner ) "Crib Your Enthusiasm" (Runner-Up A) "Mercury in Uranus" (Runner-Up B) Sports Death: "Dead Eye" ( Winner ) "Samurai Death Squad" (Runner-Up A) "Pam Caked!" (Runner-Up B) Dumbest Druggie: "Em-Bear-Assed" ( Winner ) "Curl Up And Die" (Runner-Up A) "Fecal Attraction" (Runner-Up B) Dumbest Death: "Boys 2 Dead" ( Winner ) "Bitch Zapped" (Runner-Up A) "Midnight Choker" (Runner-Up B) Most Painful Death: "Bad Max" ( Winner ) "Easy Slider" (Runner-Up A) "Bot-ily Harm" (Runner-Up B) Deathiest Death: "Titty Titty Bang Bang" ( Winner ) "Fat-ality" (Runner-Up A) "Chippin\' Dale" (Runner-Up B)'),
    'deadliestkitsch': ('Deadliest Kitsch', 'A dictator gets stuck; a security guard gets hosed; a cyclist runs out of breath; a rock climber falls; and a circus clown meets an insane posse.'),
    'gravedecisions': ('Grave Decisions', 'A politico has a sneezing fit; a gun-toting senior blows up; a road-rage woman takes one in the gut; a convict meets a shocking end; a dirty biker gets their due; and a camper boils over with love.'),
    'dirtnap': ('Dirt Nap', "A bank robber sticks his neck out; a redhead gets taken down; a tough teen meets a mailbox; a shyster shopper takes a dip; a fat man loses face; a crazy ex gets ex'd; and a farting contest turns fatal."),
    'deathtakesavacation': ('Death Takes a Vacation', 'A bouncer gets beamed; a Japanese rockstar sparks suicide; a food vendor gets deep fried; a chemical owner tries to stop a leak; a drug smuggler meets a lethal tie-dye; a mime gets pickled; and a tennis girl hits her target.'),
    'wildwilddeath': ('Wild Wild Death', "A bank robber fails badly; a fake superhero falls; a guy dies chasing views; a supervisor's date goes wrong; an art thief gets glassed; a paramedic gets high - and shocks himself dead; and a sex blogger hickeys herself to a stroke."),
    'deathpenalties': ('Death Penalties', 'A wedding singer gets choked up; a French maid trapped in an iron maiden; a chef loses face; and a muscle woman meets her maker.'),
    'dieabetic': ('Die-abetic', "A lady puckers up one last time; a tow truck driver becomes a head banger; a waitress gets a bad tip; a food critic misses the point; a turkey meets a turkey; a neck massager takes a woman's breath away; and a dancer loses heart."),
    'stardeaththelastgeneration': ('Star Death: The Last Generation', "A cat lady's love goes too fur; a burglar falls for his victim; a mob boss gets the finger; a nasty supermodel meets a dead eye; a customer is left breathless by great savings; a perfectionist overhydrates; and a man rolls over the point."),
    'deathputtingthefun': ('Death: Putting the "Fun', 'Trainer and barbells collide; a polygamist falls into his own trap; a couple wine and die; and a ticket scalper meets a red light.'),
    'sordeadaffair': ('Sor-Dead Affair', 'A man gets frisky with a statue; a rioter gets the wind knocked out; a sleepwalker goes for a swim; and a man dies with a happy ending.'),
    'lockedandlowdead': ('Locked and Low Dead', 'Socialite goes green; a short-fused man finally blows; a woman high-jumps to her death; a crooked cop reeks of decay; a wormy scam artist; a trippy trip to the market; and a bumbling mad scientist gets burned.'),
    'entertheferret': ('Enter the Ferret', 'A ferret goes up the eerie canal; a fat man squeezes into a baby swing; a female boxer goes down; a stoner gets launched; a bad man takes an acid bath; a food fight turns deadly; and a tattoo artist swallows a chain.'),
    'thinkgloballydielocally': ('Think Globally, Die Locally', "A Chinese rapper gets grilled; a mini-golfer maxes out; a super lotto winner goes super nuts; a yoga teacher is a real gas; a hipster goes down in slo-mo; a hacker gets hacked; and a warden can't lock it down."),
    'tweetsfromthedead': ('Tweets From the Dead', 'An exterminator gets exterminated; a stockbroker turns magnetic in the stomach; a wedding crasher crashes through the glass; a thief meets a meathook; a black marketeer gets blown up; a hijacker is exploded by a semi; and a ghost buster gets busted.'),
    'anewappcalleddeath': ('A New App Called Death', 'A sexy copier mishap; a scavenger loses his head; a bicycle hater gets hit; milking a pig; a winded diva; and a motel inspector stirs the dead.'),
    'deathcertificates': ('Death Certificates', 'A fitness instructor gets bounced; a bird smuggler catches the flu; coke mules get branded; a couple takes a hit; a computer thief crashes and burns; a moonshiner gets poked; and a director makes a scene.'),
    'cryingoverspilledblood': ('Crying Over Spilled Blood', 'A tennis brat gets the shaft; a sadistic loan officer; a dead-eye sniper; ghost peppers; a deadly infomercial; a jailbreak gone wrong; and a caveman discovers fire.'),
    'itsadeaddeaddeadworld': ("It's a Dead, Dead, Dead World", 'A lazy husband goes on a roll; terrorists get gassed; a germaphobe takes a deadly bath; and death hits the Jersey Shore.'),
    'deaththefinalfrontier': ('Death, The Final Frontier', 'A tease gets stoned; a drunk wife crashes a sobriety party; a filthy husband falls for a chainsaw; a garage sale turns deadly; and a strongman gets weak in the knees.'),
}

# ── Dragon Ball (1986): TMDB titles, IMDb synopses, Wikipedia saga per episode; one season S01 E1-153 ──
DRAGON_BALL = [  # index = absolute episode - 1 (feed: "Dragon Ball 003"): (saga, name, synopsis)
    ('Emperor Pilaf Saga', 'The Secret of the Dragon Balls', "Isolated martial artist Goku crosses paths with treasure-hunter Bulma, launching an unlikely duo's quest for the mythic Dragon Balls."),
    ('Emperor Pilaf Saga', "The Emperor's Quest", "On the road to the Dragon Balls, Goku and Bulma make camp, brave the wilds, and meet a lost sea turtle -- unaware Pilaf's minions are scouting a mysterious glow nearby."),
    ('Emperor Pilaf Saga', 'The Nimbus Cloud of Roshi', "Goku and Bulma help a lost sea turtle return home. As a reward, its master, the Turtle Hermit, offers Goku a magical flying cloud, but only if he can prove he's pure of heart."),
    ('Emperor Pilaf Saga', 'Oolong the Terrible', 'Goku and Bulma arrive at a village terrorized by the shape-shifting Oolong, who has been kidnapping young women. To stop him and retrieve a Dragon Ball, Goku disguises himself as a girl to confront the mischievous pig.'),
    ('Emperor Pilaf Saga', 'Yamcha the Desert Bandit', "While crossing the Diablo Desert, Goku, Bulma, and Oolong are ambushed by Yamcha, a desert bandit, and his shape-shifting companion, Puar. A fierce battle ensues, but Yamcha's fear of women unexpectedly turns the tide."),
    ('Emperor Pilaf Saga', 'Keep an Eye on the Dragon Balls', "Goku and friends continue across the desert, unaware that Yamcha is secretly trailing them. Meanwhile, Oolong's cowardice and Bulma's capsule mix-up lead to awkward mishaps as the hunt for the Dragon Balls continues."),
    ('Emperor Pilaf Saga', 'The Ox King on Fire Mountain', "Goku, Bulma, and Oolong reach Fire Mountain, where they meet the fearsome Ox-King. When Goku's identity is revealed, the Ox-King asks him to retrieve the Bansho Fan from Master Roshi to put out the flames."),
    ('Emperor Pilaf Saga', 'The Kamehameha Wave', "Goku and Chi-Chi return to Master Roshi's island to obtain the Bansho Fan, only to learn it's been discarded. Determined to help, Roshi accompanies them to Fire Mountain and unveils his powerful Kamehameha wave to extinguish the flames."),
    ('Emperor Pilaf Saga', "Boss Rabbit's Magic Touch", 'Son Goku, Bulma and Oolong arrive at a village in which the villagers seem scared of Bulma. It is soon found out to be due to her outfit having the rabbit ears associated with the Rabbit Gang, lead by Usagi Ninjinka.'),
    ('Emperor Pilaf Saga', 'The Dragon Balls are Stolen!', "Shu runs off with Bulma's suitcase, which contains their Dragon Balls. Luckily, Goku still has the Four-Star Ball."),
    ('Emperor Pilaf Saga', 'The Penalty is Pinball', 'Mai steals the Four-Star Ball from Goku. When they wake up, Pilaf sends giant pinballs rolling after them.'),
    ('Emperor Pilaf Saga', 'A Wish to the Eternal Dragon', 'To stop Emperor Pilaf, Oolong interrupts his wish for world conquest with a wish for underpants. A furious Pilaf orders them burned to death. Then Goku looks up at the full moon and unleashes an ancient evil.'),
    ('Emperor Pilaf Saga', 'The Legend of Goku', "Goku, now the Great Ape, begins destroying Pilaf's castle. Bulma, Yamcha, Oolong, and Puar are able to escape as Pilaf, Mai, and Shu start attacking Goku."),
    ('Tournament Saga', "Goku's Rival", "Goku heads towards Master Roshi's island. Suddenly, another boy named Krillin requests training from Master Roshi."),
    ('Tournament Saga', 'Look Out for Launch', "Goku and Krillin bring Launch back to Master Roshi's island. Unknown to either of them, when she sneezes, she turns into a violent blonde criminal."),
    ('Tournament Saga', 'Find That Stone!', 'Master Roshi gives the boys their final test for the day. He throws a stone into the woods, telling them to find it, and the loser must go without dinner.'),
    ('Tournament Saga', 'Milk Delivery', 'Master Roshi has the boys deliver milk in many exhausting runs.'),
    ('Tournament Saga', 'The Turtle Hermit Way', 'Goku and Krillin continue their intense training.'),
    ('Tournament Saga', 'The Tournament Begins', 'After months of training with heavy turtle shells, the boys are eager to learn fighting techniques in time for the 21st World Martial Arts Tournament.'),
    ('Tournament Saga', 'Elimination Round', 'The preliminaries of the 21st World Martial Arts Tournament begin with Goku, Krillin, and Yamcha eager to advance.'),
    ('Tournament Saga', 'Smells Like Trouble', 'In the quarterfinal matches, Krillin is in the first match against Bacterian, a giant whose stench overwhelms the enemy.'),
    ('Tournament Saga', 'Quarterfinals Begin', 'In the quarterfinals, Yamcha fights the powerful Jackie Chun. Nam fights Ranfan, who relies on seduction to win.'),
    ('Tournament Saga', 'Monster Beast Giran', "Goku's quarterfinal opponent, the monstrous Giran fights him with cheating tactics."),
    ('Tournament Saga', "Krillin's Frantic Attack!", 'The semifinals begin as Krillin and Jackie Chun fight.'),
    ('Tournament Saga', 'Danger From Above', 'Goku starts his semifinal match against Nam, who uses aerial attacks.'),
    ('Tournament Saga', 'The Grand Finals', 'After many impressive battles, the final match of the World Martial Arts Tournament has finally arrived. This ultimate showdown features crafty veteran Jackie Chun taking on the rambunctious youngster Goku.'),
    ('Tournament Saga', 'Number One Under the Moon?', "The final match between Goku and Jackie Chun continues as Jackie's hypnosis and Goku's janken fail to yield results. They are then forced to unleash their deadliest techniques."),
    ('Tournament Saga', 'The Final Blow', 'Jackie Chun reveals that the actual target of his Kamehameha wave was the moon, to de-power Goku. With both of them exhausted, they agree on a straightforward finish to the fight.'),
    ('Red Ribbon Army Saga', 'The Roaming Lake', "The river at Nam's village has run dry, and Goku finds that a dam has been built upstream by Giran and his fellow monsters."),
    ('Red Ribbon Army Saga', 'Pilaf and the Mystery Force', 'When the dragon radar is stolen, Goku follows the thief to to an antique shop with a Dragon Ball.'),
    ('Red Ribbon Army Saga', 'Wedding Plans?', "The much pursued Dragon Ball ends up in the possession of the great and powerful Ox-King – who just happens to be busy planning his daughter's wedding."),
    ('Red Ribbon Army Saga', 'The Flying Fortress - Vanished!', 'Both the Red Ribbon Army and Goku pursue Pilaf for the Dragon Ball.'),
    ('Red Ribbon Army Saga', 'The Legend of a Dragon', "As Goku searches for the Dragon Balls, he aids a group of monkeys threatened by the Red Ribbon Army. Meanwhile, Master Roshi shares an ancient legend about the Dragon Balls' origin."),
    ('Red Ribbon Army Saga', 'Cruel General Red', "As Goku closes in on the Red Ribbon Army's base, General Red's ruthless ambition comes into focus. Meanwhile, Commander Red's true, selfish reason for collecting the Dragon Balls is shockingly revealed."),
    ('Red Ribbon Army Saga', 'Cold Reception', 'The girl called Snow explains to Goku that the Red Ribbon Army is forcing their village to help them look for the Dragon Ball.'),
    ('Red Ribbon Army Saga', 'Major Metallitron', 'Goku reaches the third floor of Muscle Tower and faces Major Metallitron, a massive android who shrugs off even a Kamehameha. With brute force failing, Goku must outthink the mechanical menace to continue his rescue mission.'),
    ('Red Ribbon Army Saga', 'Ninja Murasaki is Coming!', "Goku ascends to the fourth floor of Muscle Tower, entering a forested arena. There, he faces Ninja Murasaki, a cunning adversary who employs deceptive tactics and surprise attacks to thwart Goku's rescue mission."),
    ('Red Ribbon Army Saga', 'Five Murasakis', 'Goku faces off against Ninja Murasaki inside Muscle Tower, but the fight takes a strange turn when four more identical Murasakis appear, forcing Goku into a bizarre five-on-one ninja battle.'),
    ('Red Ribbon Army Saga', 'Mysterious Android No. 8', "Goku confronts the gentle Android 8, who refuses to fight. Together, they navigate Muscle Tower's deadly traps, aiming to rescue the village chief from the Red Ribbon Army's clutches."),
    ('Red Ribbon Army Saga', 'Horrifying Buyon', "Goku and Android 8 fall into a hidden floor of Muscle Tower, where General White unleashes the grotesque monster Buyon. Goku's punches bounce off, forcing him to improvise against the rubbery foe."),
    ('Red Ribbon Army Saga', 'The Fall of Muscle Tower', "Goku confronts General White on Muscle Tower's top floor. When White resorts to underhanded tactics, Android 8 intervenes, leading to a decisive showdown that could bring down the entire tower."),
    ('Red Ribbon Army Saga', 'The Secret of Dr. Flappe', 'Eighter still has the bomb inside him, so they go to Dr. Flappe to sort the problem as Murasaki stalks them.'),
    ('Red Ribbon Army Saga', 'A Trip to the City', 'Goku reaches West City but has no idea where to find Bulma.'),
    ('Red Ribbon Army Saga', 'Master Thief, Hasky', 'General Black hires a master thief, Hasky, to get the balls from Goku.'),
    ('Red Ribbon Army Saga', 'Danger in the Air', 'Goku and friends enjoy an amusement park outing until a cunning thief targets his Dragon Balls with a mid-air trap.'),
    ('General Blue Saga', "Bulma's Bad Day", "Goku dives for an undersea Dragon Ball off a remote island, while Bulma's brush with the Red Ribbon Army draws General Blue's attention."),
    ('General Blue Saga', 'Kame House - Found!', "Seeking help to retrieve a Dragon Ball from the ocean floor, Goku and Bulma head to Master Roshi's island, unaware the Red Ribbon Army is closing in."),
    ('General Blue Saga', 'Deep Blue Sea', 'Goku, Bulma, and Krillin hunt a Dragon Ball beneath the waves, but General Blue and the Red Ribbon Army close in, turning their submarine quest into a perilous cat-and-mouse chase.'),
    ('General Blue Saga', 'Roshi Surprise', 'Goku, Bulma, and Krillin search an underwater pirate cave for a Dragon Ball while the Red Ribbon Army raids Kame House, leaving Master Roshi and Launch to deal with unwelcome visitors.'),
    ('General Blue Saga', 'The Trap is Sprung', 'Chasing a Dragon Ball into an underwater pirate stronghold, Goku, Bulma, and Krillin face a gauntlet of traps -- while General Blue closes in.'),
    ('General Blue Saga', 'Beware of Robot', 'Deep in a submerged pirate cave, Goku, Bulma, and Krillin brave lethal traps and a giant pirate robot as General Blue closes in on a long-lost Dragon Ball.'),
    ('General Blue Saga', 'The Pirate Treasure', 'Exploring a sunken pirate hideout, Goku, Bulma, and Krillin hunt a Dragon Ball through lethal traps as a relentless Red Ribbon officer shadows their every move.'),
    ('General Blue Saga', 'Blue, Black and Blue', 'In a booby-trapped pirate cave, Goku faces General Blue while Bulma and Krillin search for a Dragon Ball and a way out.'),
    ('General Blue Saga', 'Escape From Pirate Cave', 'With traps primed and time running out, Goku, Krillin, and Bulma scramble to escape a collapsing pirate cavern -- all while a relentless adversary dogs their every step.'),
    ('General Blue Saga', 'Penguin Village', "Goku's pursuit of General Blue steers Nimbus into the off-beat Penguin Village, where bizarre locals and slapstick surprises complicate his hunt for the Dragon Balls."),
    ('General Blue Saga', 'Strange Visitor', "Lost in Penguin Village, Goku teams with Arale and the Gatchans to chase General Blue; Arale's antics blow his cover, and Senbei Norimaki races to mend Goku's smashed Dragon Radar."),
    ('General Blue Saga', 'Arale vs. Blue', "General Blue infiltrates Penguin Village to swipe Goku's newly fixed Dragon Radar, but bumbling inventor Senbei and unstoppable Arale turn the theft into a madcap chase that leaves the Red Ribbon elite begging for mercy."),
    ('Commander Red Saga', 'The Land of Korin', "In the Sacred Land of Korin, the Red Ribbon Army sends Captain Yellow to seize a Dragon Ball, but guardian Bora and his son stand firm; Goku's sudden arrival on Nimbus ignites a clash that could upend the Army's plans."),
    ('Commander Red Saga', 'The Notorious Mercenary', "To silence Goku and reclaim the Dragon Balls, the Red Ribbon Army hires legendary assassin Tao Pai Pai, whose ruthless arrival at Korin's sacred land pits him against protector Bora -- and sets Goku on a deadly collision course."),
    ('Commander Red Saga', 'Tao Attacks!', 'With the Dragon Balls in his sights, ruthless assassin Mercenary Tao confronts Goku, sparking a clash of signature techniques and propelling the young warrior toward a perilous ascent of the legendary Korin Tower.'),
    ('Commander Red Saga', 'Korin Tower', 'In pursuit of the legendary Sacred Water, Goku undertakes the perilous climb of Korin Tower, pushing body and spirit toward new heights.'),
    ('Commander Red Saga', 'Sacred Water', 'Scaling Korin Tower, Goku battles fatigue and a mischievous master in pursuit of a power that could change everything.'),
    ('Commander Red Saga', 'The Return of Goku', 'After intense training atop Korin Tower, Goku rushes back to the Sacred Land to protect Upa and reclaim the four-star Dragon Ball, sparking a high-stakes rematch with the ruthless Mercenary Tao.'),
    ('Commander Red Saga', 'The Last of Mercenary Tao', "Unable to beat Goku, Mercenary Tao scales Korin Tower seeking the Sacred Water's power, but the wily guardian cat has other plans -- while Goku and Upa await the next round."),
    ('Commander Red Saga', 'Confront the Red Ribbon Army', "Goku races toward the Red Ribbon Army's headquarters as Colonel Violet hunts a Dragon Ball, setting the stage for a looming clash."),
    ('Commander Red Saga', 'A Real Bind', "Goku heads to Red Ribbon Army HQ to reclaim the Dragon Balls as Commander Red scrambles his forces and Goku's friends race to back him up, setting the stage for a high-stakes showdown."),
    ('Commander Red Saga', 'The End of Commander Red', "Goku storms the Red Ribbon Army's headquarters, plunging the fortress into chaos as panicked troops scatter and a power struggle brews, setting the stage for a decisive clash."),
    ('Commander Red Saga', 'The Last Dragon Ball', "With the final Dragon Ball in sight, Goku storms the Red Ribbon Army HQ and faces Staff Officer Black's colossal battle suit, turning the hunt into a perilous showdown."),
    ('Fortuneteller Baba Saga', 'Who is Fortuneteller Baba?', "With the final Dragon Ball missing from Bulma's radar, Goku and friends seek the elusive Fortuneteller Baba -- only to learn her help comes at a price."),
    ('Fortuneteller Baba Saga', 'We are the Five Warriors', "At Fortuneteller Baba's palace, Goku's team must face her spooky fighters one by one; winning could reveal the last Dragon Ball's location."),
    ('Fortuneteller Baba Saga', 'Deadly Battle', "In Fortuneteller Baba's arena, Yamcha duels an invisible foe as Goku rushes to rally help; the team pushes through the gauntlet for the final Dragon Ball's clue."),
    ('Fortuneteller Baba Saga', "Goku's Turn", "Fortuneteller Baba's next challenge pits Yamcha against a swift, relentless mummy atop the Devil's Toilet; with the final Dragon Ball at stake, Goku readies himself to enter the fray."),
    ('Fortuneteller Baba Saga', 'The Devilmite Beam', "At Fortuneteller Baba's arena, Goku faces a devilish challenger whose deadly technique targets the darkness in one's heart -- with the final Dragon Ball's location on the line."),
    ('Fortuneteller Baba Saga', 'The Mysterious Fifth Man', "Goku goes head-to-head with Spike the Devilman, a winged freak known for feeding off negative vibes. If the little man survives, there's a fifth fighter waiting in the wings, and he smells strangely familiar."),
    ('Fortuneteller Baba Saga', 'The Strong Ones', "At Fortuneteller Baba's tournament, the final match pits Goku against a mysterious masked fighter -- whose uncannily familiar style leaves Master Roshi uneasy."),
    ('Fortuneteller Baba Saga', 'True Colors of the Masked Man', "At Fortuneteller Baba's arena, Goku duels a mysterious masked warrior while Pilaf, Shu, and Mai set a new scheme in motion for the Dragon Balls."),
    ('Fortuneteller Baba Saga', "Pilaf's Tactics", 'Pilaf, Shu, and Mai challenge Goku to a winner-take-all bet, deploying robot suits to exploit his supposed weakness and snatch the Dragon Balls.'),
    ('Fortuneteller Baba Saga', 'The Eternal Dragon Rises', 'With all seven Dragon Balls collected, Goku and Upa head to the Land of Korin to summon the Eternal Dragon, while Yamcha seeks fresh training under Master Roshi.'),
    ('Fortuneteller Baba Saga', 'Terror and Plague', "Goku answers a little girl's plea and heads to a village terrorized by two bandits and their mysterious gourd -- where outsmarting their tricks matters as much as raw power."),
    ('Fortuneteller Baba Saga', 'Goku vs. Sky Dragon', 'On the road, Goku is drawn into a rivalry between martial arts schools and volunteers to represent a struggling master, squaring off against Sky Dragon before the king.'),
    ('Fortuneteller Baba Saga', 'Goku Goes to Demon Land', "Goku arrives in a village plagued by demons. After its princess is dragged into Demon Land, he ventures through the portal to challenge the realm's ruler and attempt a rescue."),
    ('Fortuneteller Baba Saga', 'The Rampage of InoShikaCho', 'Goku meets a family fleeing a village terrorized by InoShikaCho and rushes to stop the beast -- only to find two mysterious fighters already on the scene.'),
    ('Fortuneteller Baba Saga', 'Which Way to Papaya Island?', 'On the eve of the World Martial Arts Tournament, Goku races to Papaya Island, but a run-in with street hustlers -- and a new friend -- turns the trip into a test of his wits as much as his fists.'),
    ('Tien Shinhan Saga', 'Rivals and Arrivals', 'On Papaya Island for the World Martial Arts Tournament, the gang checks in as Goku races the registration deadline, and familiar rivals arrive to set the stage for the preliminaries.'),
    ('Tien Shinhan Saga', 'Preliminary Peril', "The preliminaries kick off at the World Martial Arts Tournament; Goku, Krillin, Yamcha, and Jackie Chun face early tests as the Crane School's Tien Shinhan and Chiaotzu arrive, igniting tensions and hinting at rivalries to come."),
    ('Tien Shinhan Saga', 'Then There Were Eight', 'As the World Martial Arts Tournament preliminaries wrap up, Goku faces King Chappa while Krillin and Yamcha fight for places among the final eight.'),
    ('Tien Shinhan Saga', 'Yamcha vs. Tien', 'At the 22nd World Martial Arts Tournament, the finalists draw lots and tensions between rival schools erupt as Yamcha and Tien square off in the opening bout.'),
    ('Tien Shinhan Saga', "Yamcha's Big Break", 'The Quarterfinals kick off as Yamcha takes on the formidable Tien Shinhan at the 22nd World Martial Arts Tournament -- a clash of styles and pride that hints at unseen techniques and higher stakes ahead.'),
    ('Tien Shinhan Saga', 'Full-Moon Vengeance', 'At the World Martial Arts Tournament, Jackie Chun faces Man-Wolf, a vengeful challenger driven by a full-moon grudge, in an offbeat bout where clever tactics matter as much as raw power.'),
    ('Tien Shinhan Saga', 'The Dodon Wave', 'At the 22nd World Martial Arts Tournament, Krillin faces the enigmatic Chiaotzu, whose psychic powers and the Dodon Ray put Crane School techniques on display as rival students and masters look on.'),
    ('Tien Shinhan Saga', 'Counting Controversy!!', "At the 22nd World Martial Arts Tournament, Krillin faces Chiaotzu's unnerving psychic techniques, turning the match into a battle of wits, while trouble for Goku brews outside the ring."),
    ('Tien Shinhan Saga', 'Goku Enters the Ring', "At the 22nd World Martial Arts Tournament, Goku's quarterfinal against movie star Pomput is threatened when a shady manager schemes to keep him from the ring."),
    ('Tien Shinhan Saga', 'Tien Shinhan vs. Jackie Chun', 'The first semifinal begins at the World Martial Arts Tournament, pitting Tien Shinhan against the enigmatic Jackie Chun in a showcase of high-level techniques and mind games.'),
    ('Tien Shinhan Saga', 'Stepping Down', "At the 22nd World Martial Arts Tournament, Jackie Chun and Tien Shinhan's semifinal intensifies -- blinding techniques, clever counters, and a clash of ideals keep the arena on edge."),
    ('Tien Shinhan Saga', 'Goku vs. Krillin', 'At the World Martial Arts Tournament, Goku and Krillin face each other in a spirited semifinal match that balances rivalry and respect, showcasing how far both have come.'),
    ('Tien Shinhan Saga', "Tail's Tale", 'At the 22nd World Martial Arts Tournament, friends-turned-rivals Goku and Krillin face off in a fast semifinal where speed and strategy test their bond and push both fighters to new limits.'),
    ('Tien Shinhan Saga', 'Final Match: Goku vs. Tien', 'At the 22nd World Martial Arts Tournament, the final begins: Goku vs. Tien. Friends scramble for seats as the rivals mix speed, skill, and strategy, setting the stage for a fierce, high-stakes duel.'),
    ('Tien Shinhan Saga', "Victory's Edge", 'World Martial Arts Tournament final: Tien Shinhan unveils his "Volleyball Fist" against Goku, who answers with newfound intensity, pushing both fighters toward their limits.'),
    ('Tien Shinhan Saga', "Tien's Insurrection", 'Goku duels Tien at the 22nd World Martial Arts Tournament, a high-stakes clash that tests skill, pride, and the meaning of a fair fight.'),
    ('Tien Shinhan Saga', 'The Spirit Cannon', 'At the 22nd World Martial Arts Tournament, Goku and Tien push their match to new heights, unveiling surprising techniques as pride, endurance, and strategy clash.'),
    ('Tien Shinhan Saga', 'The Fallen', "With the arena obliterated, Goku and Tien's World Martial Arts Tournament final becomes a gravity-defying test of endurance and ingenuity as both push beyond the ring to see who truly stands above."),
    ('King Piccolo Saga', 'Enter King Piccolo', 'After the tournament, a shocking attack sends Goku after a shadowy assailant, while Master Roshi recognizes signs of an ancient evil tied to his past.'),
    ('King Piccolo Saga', 'Tambourine Attacks!', 'King Piccolo sets his plan in motion as his assassin Tambourine hunts tournament fighters; Goku, weakened by hunger, gives chase -- pushing both toward a dangerous encounter.'),
    ('King Piccolo Saga', 'Mark of the Demon', "While Tambourine targets Earth's fighters, King Piccolo sets a new plan in motion for the Dragon Balls. Stranded and starving, Goku encounters a mysterious mountain man who may change his path."),
    ('King Piccolo Saga', 'Here Comes Yajirobe', "Goku's search leads him to the blunt swordsman Yajirobe; when a sinister creature arrives for the Dragon Ball, the two must quickly decide who will face it."),
    ('King Piccolo Saga', 'Terrible Tambourine', "Tambourine's rampage continues with Yamcha in his sights. Master Roshi leads Tien and Chiaotzu to gather the Dragon Balls, while Goku seeks Yajirobe's Dragon Ball."),
    ('King Piccolo Saga', "Tien's Atonement", "Roshi's Dragon Ball hunt leads to a risky deal; Tien crosses paths with an old rival, while Goku's chase after Yajirobe draws a ruthless assassin."),
    ('King Piccolo Saga', "Goku's Revenge", 'At last, Goku confronts Tambourine for a long-awaited rematch, while Roshi and Tien pursue the Dragon Balls as an ominous force closes in.'),
    ('King Piccolo Saga', 'Goku vs. King Piccolo', 'Goku confronts King Piccolo for the first time -- alone and with the Dragon Balls at stake -- as their showdown begins.'),
    ('King Piccolo Saga', 'Piccolo Closes In', "Reeling from his clash with King Piccolo, Goku races for Korin Tower while Master Roshi and Tien set a risky trap to seize the remaining Dragon Balls and halt King Piccolo's reign."),
    ('King Piccolo Saga', "Roshi's Gambit", 'Roshi confronts King Piccolo, betting everything on an ancient sealing technique as the tyrant closes in on the Dragon Balls.'),
    ('King Piccolo Saga', "King Piccolo's Wish", 'With the Eternal Dragon within reach, King Piccolo seeks to make his wish. Tien and Chiaotzu attempt to intervene, while Goku and Yajirobe head for Korin Tower.'),
    ('King Piccolo Saga', 'Siege on Chow Castle', "With King Piccolo bearing down on Chow Castle, Goku and Yajirobe head for Korin's Tower seeking aid, while Tien and friends regroup for the fight ahead."),
    ('King Piccolo Saga', 'Conquest and Power', 'King Piccolo tightens his grip on Earth as Goku and Yajirobe reach Korin Tower for guidance, while Tien rushes to master a risky sealing technique -- and a shaken kingdom faces a grim ultimatum.'),
    ('King Piccolo Saga', 'Awaken Darkness', 'Goku braves an icy labyrinth to find the Ultra Divine Water while a mysterious darkness awakens below.'),
    ('King Piccolo Saga', 'A Taste of Destiny', 'Goku navigates a frozen maze in pursuit of the Ultra Divine Water, confronting deceptive reunions and perilous tests that blur reality from illusion.'),
    ('King Piccolo Saga', 'The Ultimate Sacrifice', "Under King Piccolo's reign, Tien prepares a forbidden technique and sets out to confront him, while Goku, renewed by a perilous trial, launches toward the battle that could decide Earth's fate."),
    ('King Piccolo Saga', 'Prelude to Vengeance', "King Piccolo targets West City as Tien reaches King's Castle -- only to confront a formidable new creation."),
    ('King Piccolo Saga', 'Battle Cry', "As King Piccolo tightens his grip, Tien confronts a brutal new creation at the King's Castle, while Goku races to the battlefield -- stopping to protect loved ones along the way."),
    ('King Piccolo Saga', 'Goku Strikes Back', 'Goku confronts King Piccolo in the capital, igniting a high-stakes showdown as allies race to the scene and the kingdom holds its breath.'),
    ('King Piccolo Saga', 'The Biggest Crisis', "At Central City's King Castle, Goku squares off with King Piccolo in a high-stakes battle as news spreads and his friends race to help."),
    ('King Piccolo Saga', 'Final Showdown', 'Goku stakes everything against King Piccolo in an all-or-nothing showdown, as a ruthless hostage ploy turns the battle into a dangerous gamble.'),
    ('Piccolo Jr. Saga', 'Lost and Found', 'After the King Piccolo crisis, Goku searches for his Power Pole -- the key to reaching a hidden sanctuary above the clouds -- while his friends regroup and the world begins to heal.'),
    ('Piccolo Jr. Saga', 'Temple Above the Clouds', 'Goku ascends the Power Pole to a temple above the clouds, where a serene attendant tests his worth before he can request an audience; meanwhile, reporters descend on Kame House.'),
    ('Piccolo Jr. Saga', "Earth's Guardian Emerges", "Atop the Lookout, Goku's training with Mr. Popo becomes a test of resolve as a mysterious figure challenges his path -- bringing him closer to a way to restore what was lost."),
    ('Piccolo Jr. Saga', 'Eternal Dragon Resurrected', 'As Goku begins training with Kami, the Eternal Dragon is restored and his friends gather to make a pivotal wish -- setting the stage for the next World Martial Arts Tournament.'),
    ('Piccolo Jr. Saga', 'Quicker than Lightning', "Under Kami and Mr. Popo's watch, Goku braves Mount Rumble to claim the Sacred Crown, sharpening a sixth sense to outrun lightning while his friends continue their own training."),
    ('Piccolo Jr. Saga', 'Secret of the Woods', 'Mr. Popo sends Goku into a quiet forest to find a teacher who can train his mind -- not his fists.'),
    ('Piccolo Jr. Saga', 'The Time Room', 'Sent by Mr. Popo into the Time Room, Goku trains in the past and crosses paths with a young Master Roshi and the Crane Hermit.'),
    ('Piccolo Jr. Saga', "Goku's Doll", "Mr. Popo grants Goku's wish for the ultimate sparring partner, forcing him to battle a powerful double while Tien, Krillin, Yamcha and Chiaotzu journey toward Korin Tower to begin their own intense training."),
    ('Piccolo Jr. Saga', 'Walking Their Own Ways', "As Goku trains with Mr. Popo to sharpen his ki sense, Tien, Krillin, Yamcha and Chiaotzu's search for Korin's Tower leads them to a remote village in danger when its sacred mountain suddenly erupts."),
    ('Piccolo Jr. Saga', 'Hotter than Lava', 'As Goku struggles to master his ki under Mr. Popo, Tien, Yamcha, Krillin and Chiaotzu battle an erupting volcano, racing to divert its lava before it engulfs a remote mountain village.'),
    ('Piccolo Jr. Saga', 'Changes', 'After three years of training, Goku, Tien, Krillin, Yamcha and Chiaotzu reunite at the 23rd World Martial Arts Tournament, but a sinister new contestant suggests the real battle is only beginning.'),
    ('Piccolo Jr. Saga', 'Preliminary Peril', 'At the 23rd World Martial Arts Tournament, Goku and his friends enter the brutal preliminaries, where a mysterious young fighter and a long-forgotten enemy raise the stakes for everyone.'),
    ('Piccolo Jr. Saga', 'Battle of the Eight', 'The brutal preliminaries of the 23rd World Martial Arts Tournament reach their climax as returning heroes, vengeful foes and a mysterious girl battle for a coveted place among the final eight fighters.'),
    ('Piccolo Jr. Saga', 'Tien Shinhan vs. Mercenary Tao', 'At the 23rd World Martial Arts Tournament, Tien squares off against his vengeful former master Mercenary Tao, while Goku is matched with a mysterious woman who seems furious with him.'),
    ('Piccolo Jr. Saga', 'Anonymous Proposal', 'At the World Martial Arts Tournament, Goku battles a fierce female fighter entered as "Anonymous." Her anger hints at unfinished business, and she vows to reveal her identity only if Goku can defeat her.'),
    ('Piccolo Jr. Saga', 'The Mysterious Hero', 'At the 23rd World Martial Arts Tournament, Krillin battles the fearsome Piccolo Jr., while Yamcha squares off with a clumsy contender called Hero -- whose odd luck and stumbles may be an act.'),
    ('Piccolo Jr. Saga', 'Rematch', 'At the World Martial Arts Tournament, Yamcha faces the enigmatic Hero, then Goku and Tien kick off their long-awaited rematch.'),
    ('Piccolo Jr. Saga', 'Goku Gains Speed', "At the World Martial Arts Tournament, Goku and Tien's rematch intensifies when Tien's incredible speed corners Goku, prompting an unexpected adjustment and forcing Tien to debut a new technique."),
    ('Piccolo Jr. Saga', 'The Four Faces of Tien', 'Tien uses a new technique to create multiple copies of himself, forcing Goku to fight four opponents at once during their World Martial Arts Tournament rematch.'),
    ('Piccolo Jr. Saga', 'Kami vs. Piccolo', "Goku wants to fight Piccolo Jr., but the tournament's mysterious Hero faces him in the semifinals, setting a dangerous plan in motion that could decide the championship and Earth's fate."),
    ('Piccolo Jr. Saga', 'Battle for the Future', "With the world at stake and Kami's fate uncertain, Goku enters the World Martial Arts Tournament final to battle Piccolo Jr., a ruthless challenger bent on domination."),
    ('Piccolo Jr. Saga', 'Super Kamehameha', 'In the 23rd World Martial Arts Tournament final, Piccolo Jr. threatens the arena with a devastating blast. With the crowd in peril, Goku gathers his strength for an ultimate Super Kamehameha.'),
    ('Piccolo Jr. Saga', 'Junior No More', 'Piccolo reveals his true nature in the World Martial Arts Tournament final, sparking panic. As he transforms and the stadium clears, Goku faces a larger-than-life challenge.'),
    ('Piccolo Jr. Saga', "Goku's Trap", 'As the tournament final intensifies, Goku gambles on a daring strategy against Piccolo, whose mounting fury pushes their battle toward a devastating new level.'),
    ('Piccolo Jr. Saga', 'Goku Hangs On', 'Piccolo resorts to his ultimate attack, destroying the entire island and seemingly Goku.'),
    ('Piccolo Jr. Saga', 'The Victor', 'Piccolo flies to the sky to finish off his nemesis. However, Goku has a surprise in store for him.'),
    ('Piccolo Jr. Saga', 'Dress in Flames', 'Goku and Chichi prepare for their wedding.'),
    ('Piccolo Jr. Saga', 'The Fire-Eater', 'The people are unable to extinguish the fire consuming the castle, so Goku and Chi Chi seek another Bansho fan.'),
    ('Piccolo Jr. Saga', 'Outrageous Octagon', 'Goku and Chi Chi search for the Bansho fan in a snowy mountain.'),
    ('Piccolo Jr. Saga', 'Mystery of the Dark World', "Goku realizes that the fan won't work and he must go to the Dark World."),
    ('Piccolo Jr. Saga', 'The End, the Beginning', 'In the series finale, Goku and Chi Chi fight to make their wedding go as planned.'),
]

# ── Dragon Ball Z: Wikipedia original NA dub titles (uncut re-dub title where the old dub merged
#    episodes, and for 68-74), TMDB sagas / season numbering / synopses (dashes -> en dash) ──
DRAGON_BALL_Z = [  # index = absolute episode - 1 (feed: "Dragon Ball Z 140" = S05 E01): (season, ep, saga, name, synopsis)
    (1, 1, 'Saiyan Saga', 'The New Threat', 'Goku’s quiet life with his family and friends is about to be interrupted. A new threat – a powerful and sinister alien – is on its way to Earth.'),
    (1, 2, 'Saiyan Saga', 'Reunions', 'Goku and Gohan attend a reunion on Roshi’s island, where Goku introduces his son to all of his old friends. The smiles quickly fade, however, as an unexpected visitor – Raditz – lands on the island.'),
    (1, 3, 'Saiyan Saga', "The World's Strongest Team", 'Raditz has kidnapped Gohan, and unless Goku agrees to join the sinister Saiyan, he may never see his son again! All hope is not lost, however, as a second visitor arrives, and Goku forges an unlikely alliance!'),
    (1, 4, 'Saiyan Saga', "Gohan's Hidden Powers", 'Piccolo may have a way to stop Raditz – the Makankosappo! There’s only one problem. He needs time to gather energy for the blast, which means Goku must fight Raditz alone!'),
    (1, 5, 'Saiyan Saga', "Gohan's Rage", 'Gohan unleashes a mighty attack that not even Radtiz can resist! But as quickly as his power appears, it vanishes. When Raditz prepares to strike back, Goku must make the ultimate sacrifice to save his son!'),
    (1, 6, 'Saiyan Saga', 'No Time Like the Present', 'Piccolo takes Gohan into the wild for a harsh training program. Meanwhile, Goku embarks on a new adventure in the next world, as he travels the endless Snake Way to reach the legendary King Kai!'),
    (1, 7, 'Saiyan Saga', 'Day 1', 'Gohan begins his first day of Piccolo’s training. Alone in the wilderness, he must quickly learn to take care of himself. But that isn’t easy when he’s tired, hungry – and being chased by bloodthirsty dinosaurs!'),
    (1, 8, 'Saiyan Saga', 'Gohan Goes Bananas!', 'Korin wants Krillin, Yamcha, Tien, and Chiaotzu to report for special training! Meanwhile, Gohan’s grueling training causes him to undergo a shocking transformation!'),
    (1, 9, 'Saiyan Saga', 'The Strangest Robot', 'To escape a pack of wild animals, Gohan ventures into an ancient cave, where he meets an old Capsule Corp robot. The robot has lived alone in the cave for over 30 years, and he’s not happy to have visitors!'),
    (1, 10, 'Saiyan Saga', 'A New Friend', 'Gohan’s wilderness adventure continues, as he makes a new dinosaur friend! He’s happy to finally have some company until he’s harshly reminded that not all dinosaurs are friendly!'),
    (1, 11, 'Saiyan Saga', 'Trouble on Arlia', 'On planet Arlia, Vegeta and Nappa become prisoners of the tyrant king who rules the planet. After a brief scuffle with the monster Yeddy, the Arlians realize that the two Saiyans are more than they can handle.'),
    (1, 12, 'Saiyan Saga', 'Global Training', 'Gohan spends his day tormenting a T-Rex. Across the planet, Tien and Chiaotzu find their training interrupted by Launch. Meanwhile, Goku tries to find King Kai on Snake Way.'),
    (1, 13, 'Saiyan Saga', 'Goz and Mez', 'Goku encounters two giant ogres who want nothing more than to use the hero as a play toy! If he can defeat their challenges, the ogres vow to show him the way back to Snake Way.'),
    (1, 14, 'Saiyan Saga', "Princess Snake's Hospitality", 'Back on Snake Way, Goku comes across a house he believes might belong to King Kai! Unfortunately, the dwelling is inhabited by Princess Snake, and she’ll do anything to keep Goku as her prisoner forever!'),
    (1, 15, 'Saiyan Saga', 'Dueling Piccolos', 'Piccolo flies off the handle during his fight with Raditz and splits in two! Meanwhile, Gohan decides to take a raft across the sea to visit his mother, gets caught in a storm, and suddenly remembers that he can’t swim!'),
    (1, 16, 'Saiyan Saga', 'Plight of the Children', 'Gohan finds shelter with a gang of orphans living on the run from meddling adults. The group’s leader hatches a plan to take the kids to a safer hiding place, but when the police show up everything goes wrong!'),
    (1, 17, 'Saiyan Saga', 'Showdown in the Past', 'Earth’s top warriors visit Kami’s Pendulum Room where the past, present, and future co-exist. After a trip back in time, they realize they’ll need to train harder to stand a chance against the approaching Saiyans.'),
    (1, 18, 'Saiyan Saga', 'The End of Snake Way', 'Gohan continues training, but a full moon causes the young Saiyan to rampage out of control! Meanwhile, Goku makes it to the end of Snake Way only to mistake a friendly ape named Bubbles for King Kai!'),
    (1, 19, 'Saiyan Saga', 'A Fight Against Gravity... Catch Bubbles!', 'The intense gravity of King Kai’s planet makes Goku’s training difficult, but when he learns that the Saiyans are used to extreme fighting conditions, Goku is inspired to give it his all. Will it be enough?'),
    (1, 20, 'Saiyan Saga', 'The Legend of the Saiyans', 'After Goku struggles to bash Gregory with a hammer, King Kai inspires him with the story of the Saiyan race – and offers to train him personally! Will it be enough to stop the looming Saiyan invasion?'),
    (1, 21, 'Saiyan Saga', 'A Black Day for Planet Earth', 'Goku’s training is complete, so the gang summons the Eternal Dragon to wish him back to life. There’s only one day left before the Saiyans arrive. Unfortunately, it will take Goku two days to return!'),
    (1, 22, 'Saiyan Saga', 'The Battle Begins... Goku Where Are You?', 'Vegeta and Nappa mark their arrival with the destruction of an entire city! When the Z-Fighters confront them, the heroes must face an onslaught of Saibamen under the command of the Saiyans.'),
    (1, 23, 'Saiyan Saga', 'The Saibamen Strike', 'Krillin, Piccolo, and Gohan stand face to face with the sinister Saiyans and their diabolical henchmen. The villains have already proven terrifyingly powerful. Can Earth’s heroes hold out until Goku arrives?'),
    (1, 24, 'Saiyan Saga', 'Nappa... The Invincible?', 'Enraged over the loss of Yamcha, Krillin unleashes a powerful attack that destroys the maniacal Saibamen once and for all. Now Earth’s defenders must battle the Saiyans themselves – starting with Nappa.'),
    (1, 25, 'Saiyan Saga', 'Sacrifice', 'Chiaotzu sacrifices himself to save his friends from Nappa, but when the smoke clears, the villain still stands! Luckily, Tien has one trick left that could forever silence the Saiyan warrior!'),
    (1, 26, 'Saiyan Saga', "Nappa's Rampage", 'Vegeta has called a halt to the fighting, and Nappa uses the time to go on a rampage! Meanwhile, Goku reaches the end of Snake Way and races to rejoin his friends – but is he already too late?'),
    (1, 27, 'Saiyan Saga', "Time's Up!", 'Piccolo, Gohan, and Krillin do their best to stop the Saiyans from finding the Dragon Balls. Meanwhile, Goku rushes back to Earth on the Flying Nimbus, armed with more power than ever before!'),
    (1, 28, 'Saiyan Saga', 'The Return of Goku', 'Piccolo makes the ultimate sacrifice to save Gohan from the rampaging Saiyans. Just when all seems lost, Goku returns to Earth with an incredible new level of power and confronts the invaders.'),
    (1, 29, 'Saiyan Saga', 'Goku Strikes Back', 'Locked in battle with the Saiyans, Goku gives Nappa a brutal demonstration of the training he received from King Kai. Broken and defeated, Nappa must now face the ferocious wrath of Vegeta!'),
    (1, 30, 'Saiyan Saga', 'Goku vs. Vegeta', 'Goku decides to take on mighty Vegeta all by himself! The two appear evenly matched, but both are hiding their true strength. The epic battle is underway – which mighty warrior will claim victory?'),
    (1, 31, 'Saiyan Saga', 'Saiyan Sized Secret', 'Vegeta and Goku continue trading brutal blows, but the action intensifies when Vegeta reveals the secret power of the Saiyans: the ability to transform into a giant, planet-destroying ape!'),
    (1, 32, 'Saiyan Saga', 'Vegeta... Saiyan Style!', 'Goku feels the brunt of Vegeta’s fully-realized Saiyan power! Earth’s greatest hero is left with no choice except to use the Spirit Bomb. If his attack fails, he may find himself completely doomed!'),
    (1, 33, 'Saiyan Saga', 'Hero in the Shadows', 'With Goku caught in the clutches of the giant ape Vegeta, Krillin attacks with his Destructo Disk! When his effort falls short, an unlikely hero steps out of the shadows!'),
    (1, 34, 'Saiyan Saga', "Krillin's Offensive", 'Goku passes the power of the Spirit Bomb to Krillin, who – with King Kai’s guidance – launches the bomb at Vegeta. The Saiyan is sent flying into the sky, but is the evil warrior really gone for good?'),
    (1, 35, 'Saiyan Saga', 'The Battle Ends', 'Vegeta is crushed beneath the full weight of Gohan’s giant ape form! With the Saiyan battered and defeated, Krillin moves to finish the Saiyan with a final blow – but Goku has other plans.'),
    (1, 36, 'Saiyan Saga', 'Picking Up the Pieces', 'The gang mourns the loss of Yamcha, Tien, Chiaotzu, and Piccolo. With Kami gone, Earth’s Dragon Balls have disappeared. Will the surviving heroes find a way to wish their fallen friends back to life?'),
    (1, 37, 'Saiyan Saga', 'Plans for Departure', 'Bulma accidentally destroys the Saiyan spaceship! Luckily, Mr. Popo reveals the existence of another ship that may be able to reach Namek. Can they find it in time, and will the old ship still work if they do?'),
    (1, 38, 'Saiyan Saga', 'Nursing Wounds', 'Goku, Krillin, and Gohan prepare for the return of the Saiyans. Meanwhile, Bulma and Mr. Popo search for a second spaceship capable of transporting her to Planet Namek.'),
    (1, 39, 'Saiyan Saga', 'Friends or Foes?', 'Gohan, Bulma, and Krillin blast off for Planet Namek in search of the magic Dragon Balls, but their journey quickly turns chaotic when they encounter a bizarre situation in the vacuum of space!'),
    (2, 1, 'Namek Saga', 'Held Captive', 'Bulma, Gohan, and Krillin are mistaken for friends of Frieza and taken prisoner by an angry army of children! To regain their freedom and continue on their mission, the gang must convince the kids of their innocence.'),
    (2, 2, 'Namek Saga', 'Look Out Below', 'A near-fatal crash landing turns out to have a silver lining when Bulma, Gohan, and Krillin are rescued by two friendly Namekians who agree to help them locate the seven Dragon Balls.'),
    (2, 3, 'Namek Saga', 'Hunt for a Dragon Ball', 'Gohan, Krillin, and Bulma continue their search for the Dragon Balls with the help of their new friend Zaacro. Back on Earth, Goku has escaped from the hospital to begin training for his upcoming re-match with Vegeta.'),
    (2, 4, 'Namek Saga', "Who's Who?!", 'As Bulma, Krillin, and Gohan close in on the last of the Dragon Balls, they uncover a shocking secret about their Namekian friends. Meanwhile, Goku works to build up his strength, and Vegeta sets his sights on revenge!'),
    (2, 5, 'Namek Saga', 'Touchdown on Namek', 'Bulma, Krillin, and Gohan finally continue their quest to locate all seven Dragon balls. Unfortunately, the gang soon discovers that they aren’t the only ones seeking the magical orbs!'),
    (2, 6, 'Namek Saga', 'Face-off on Namek', 'Krillin, Gohan, and Bulma are horrified to see Vegeta’s space pod land on Planet Namek, but the Saiyan Prince is the least of their problems. Yet another epically evil villain has come to Namek in search of the Dragon Balls!'),
    (2, 7, 'Namek Saga', 'The Ruthless Frieza', 'With the odds are rapidly mounting against them, Krillin and Gohan will need some serious help if they hope to recover the Dragon Balls from Frieza and his henchmen.'),
    (2, 8, 'Namek Saga', 'The Nameks versus Frieza', 'Krillin and Gohan get their first glimpse of Frieza’s cruelty as the villain unleashes his henchmen upon an unsuspecting Namek village. Frieza wants the fifth Dragon Ball, and he is prepared to learn its location by any means necessary!'),
    (2, 9, 'Namek Saga', 'Escape from Dodoria', 'Gohan risks his life to rescue a Namek boy from the clutches of Frieza’s evil henchmen. Now Gohan and Krillin have an even bigger problem on their hands: Dodoria is chasing them, and he won’t stop until he has his revenge!'),
    (2, 10, 'Namek Saga', 'Secrets Revealed', 'Dodoria’s search for Krillin and Gohan brings him face to face with an unexpected foe – Vegeta! The Saiyan prince has a score to settle with Dodoria, and the time for a final showdown between these two powerful villains has arrived!'),
    (2, 11, 'Namek Saga', 'A Collision Course', 'Goku’s journey to Namek takes an unexpected detour when his spaceship is knocked off course by an asteroid! Goku has to act fast to get his ship back on track because he’s headed straight for the fiery center of a star!'),
    (2, 12, 'Namek Saga', 'Vegeta Has a Ball', 'With his new abilities, Vegeta quickly tracks down and forcefully acquires another Dragon Ball. Now, there is only one magic orb left to find, and Dende knows who has it – the Eldest Namekian!'),
    (2, 13, 'Namek Saga', 'The Past and Future', 'King Kai becomes concerned after learning that Goku is on a collision course with the ruthless Frieza. Meanwhile, back on Planet Namek, the battle between Vegeta and Zarbon has begun!'),
    (2, 14, 'Namek Saga', 'Zarbon Transformed', 'Vegeta’s latest battle heats up as Zarbon reveals his true power: the ability to transform into a monstrous beast! With his increased size and strength, Zarbon seems ready to turn the lights out on the Saiyan Prince – permanently!'),
    (2, 15, 'Namek Saga', 'The Eldest Namek', 'When Krillin speaks to the Eldest Namekian, he gets a double surprise! Not only does he receive a Dragon Ball, but the sleeping powers within him are awoken! Will Krillin’s incredible new strength be enough to save his friends?'),
    (2, 16, 'Namek Saga', 'Get Vegeta!', 'Yamcha, Tien, and Chiaotzu continue training, but their workout gets intense when Piccolo challenges them all to a three-on-one bout! Back on Namek, Frieza’s henchmen try to revive Vegeta in order to obtain the missing Dragon Ball.'),
    (2, 17, 'Namek Saga', 'Vegeta Revived', 'Vegeta escapes from the clutches of Frieza, and steals the Dragon Balls in the process! Elsewhere, Goku’s journey through space grows perilous as his ship is caught in a powerful magnetic storm!'),
    (2, 18, 'Namek Saga', 'A Heavy Burden', 'Krillin returns from his meeting with the Eldest Namekian only to be greeted by a pair of unwelcome visitors: Vegeta and Zarbon! Meanwhile, Gohan discovers the seventh and final Dragon Ball!'),
    (2, 19, 'Namek Saga', 'Immortality Denied', 'The Ginyu Force has been dispatched to Planet Namek to help search for the Dragon Balls. Unaware of this new threat, Krillin and Gohan struggle to keep the seventh Dragon Ball from falling into Vegeta’s evil hands.'),
    (2, 20, 'Namek Saga', 'Big Trouble for Bulma', 'While Krillin and Gohan visit the Eldest Namekian, they leave the seventh Dragon Ball their hidden camp. When the Dragon Ball mysteriously disappears, Bulma must embark on a daring underwater adventure to get it back!'),
    (2, 21, 'Namek Saga', 'Scramble for the Dragon Balls!', 'Bulma is taken hostage by Frieza’s evil henchmen, who force her to lead them on an underwater quest for the Dragon Balls. Without Gohan and Krillin to save her, she’ll have to outsmart her captors – or wind up sleeping with the fishes!'),
    (2, 22, 'Namek Saga', 'Arrival of the Ginyu Force', 'Krillin and Gohan complete their journey to Guru’s house, but little do they know, Vegeta is hot on their trail! Can Guru unlock Gohan’s hidden powers in time to hold off the rampaging Saiyan’s wrath?'),
    (2, 23, 'Namek Saga', 'Elite Fighters of the Universe... The Ginyu Force', 'The Ginyu Force has arrived on Planet Namek! Now, Vegeta, Krillin, and Gohan must form an uneasy alliance as they stand face to face with five of the fiercest warriors in the universe!'),
    (2, 24, 'Namek Saga', 'Time Tricks and Body Binds', 'The battle with the Ginyu Force begins, as Gohan and Krillin launch a barrage of explosive energy blasts at Guldo! The Heroes are rendered helpless by Guldo’s Mind Blind technique, and this time, there is no one to save them!'),
    (2, 25, 'Namek Saga', 'No Refuge From Recoome', 'The battle with Guldo may be over, but the real nightmare is just beginning! Recoome, the most massive member of the Ginyu Force, is ready to fight, and even the mighty Vegeta’s attacks have no effect on this monstrous foe!'),
    (2, 26, 'Namek Saga', 'Enter Goku', 'With Krillin and Vegeta both out of commission, only Gohan remains to carry on the fight against Recoome! The young Saiyan must summon every ounce of his strength and courage in order to face this powerful foe.'),
    (2, 27, 'Namek Saga', "Goku's New Power", 'Goku has arrived on Planet Namek, and without a second to lose! Gohan and Krillin are hanging by a thread, held at the mercy of the Ginyu Force! Has Goku’s training in 100-times gravity prepared him to face these powerful foes?'),
    (2, 28, 'Namek Saga', 'A Legend Revealed', 'As Vegeta, Krillin, and Gohan look on, Goku easily deflects the attacks of Jeice and Burter, two of the Force’s fiercest warriors. Could Goku have become what Vegeta thought was only a legend: a Super Saiyan?'),
    (2, 29, 'Namek Saga', 'Ginyu Assault', 'When Goku proves too much for Burter and Jeice to handle on their own, Jeice retreats in search of reinforcements. Now, the real test for Goku and his newly-acquired powers is about to begin as Captain Ginyu enters the fight!'),
    (2, 30, 'Namek Saga', 'Incredible Force!', 'As the battle between Goku and Captain Ginyu rages on, Gohan and Krillin steal the unguarded Dragon Balls from Frieza’s ship. It’s a race against time, and our heroes must unlock the power of the Dragon Balls before it’s too late!'),
    (2, 31, 'Namek Saga', 'Frieza Approaches', 'Goku astounds Captain Ginyu with his amazing new powers, but the Captain still has a few tricks up his sleeve! Meanwhile, Frieza arrives at the home of the Eldest Namek and begins a battle with the noble warrior, Nail!'),
    (2, 32, 'Namek Saga', 'Goku is Ginyu and Ginyu is Goku', 'In an attempt to save the Elder, Nail fights a hopeless battle against the ruthless Frieza. Meanwhile, finding himself no match for Goku’s superior abilities, Captain Ginyu unleashes his ultimate attack, the Body Switch Technique!'),
    (2, 33, 'Namek Saga', 'Calling the Eternal Dragon', 'Armed with the Dragon Radar, Gohan and Krillin recover the seven Dragon Balls from their hiding places. But before they can summon the Eternal Dragon to make their wish, they are confronted by a powerful new enemy – Goku?!'),
    (2, 34, 'Namek Saga', 'Gohan, Defeat Your Dad!', 'After taking control of Goku’s body, Captain Ginyu turns his attention to Gohan and Krillin! With Goku trapped in the Captain’s broken body, it’s up to Gohan to stop the rampaging Ginyu!'),
    (2, 35, 'Namek Saga', 'Captain Ginyu... The Frog', 'As the bout between Captain Ginyu and Vegeta heats up, Goku summons the last of his strength and tricks his foe into reversing the Body Switch Technique. Now, Goku, Krillin, and Gohan must join forces with Vegeta for the battle with Frieza.'),
    (3, 1, 'Frieza Saga', 'Password is Porunga', 'Having acquired all seven Namekian Dragon Balls, Krillin and Gohan are ready to summon the dragon and make their wish. There’s just one problem: they don’t know the password!'),
    (3, 2, 'Frieza Saga', "Piccolo's Return", 'With the help of young Dende, Krillin and Gohan learn they will be granted three wishes! But even as Krillin and Gohan call upon the dragon, Vegeta races to the scene on a mission to wish for mortality!'),
    (3, 3, 'Frieza Saga', 'The Fusion', 'With the Dragon Balls gone and his plan in ruins, Frieza unleashes his fury upon Vegeta, Gohan, and Krillin. Elsewhere, the newly-revived Piccolo finds himself on Planet Namek. Will his arrival be enough to turn the tide?'),
    (3, 4, 'Frieza Saga', 'Fighting Power: One Million?', 'Frieza reveals a dark secret from Vegeta’s past, but the villain has an even more shocking secret in store for the Z-fighters! As the monster’s power level rises to terrifying new heights, all hope for the universe seems lost!'),
    (3, 5, 'Frieza Saga', 'Gohan Attacks', 'Frieza claims his first victim, Krillin, and Gohan must summon every ounce of his strength in order to save his friend. Can the young Saiyan put a stop to Freiza’s ruthless onslaught, or is he destined to become the next victim?'),
    (3, 6, 'Frieza Saga', 'Piccolo the Super-Namek', 'Gohan and Krillin continue their struggle against the overwhelming powers of Frieza, but as the fighting reaches its peak, a new warrior arrives on the battlefield to aid them in their efforts!'),
    (3, 7, 'Frieza Saga', 'Deja Vu', 'Piccolo quickly takes control of the battle with Frieza, and the putrid purple monster is shocked to learn the secret behind his opponent’s powers!'),
    (3, 8, 'Frieza Saga', "Frieza's Second Transformation", 'Just as it appears that Piccolo has gained the upper hand, Frieza quickly dashes all hopes for victory by revealing his second monstrous transformation!'),
    (3, 9, 'Frieza Saga', 'Another Transformation?', 'Unable to watch as Piccolo is overwhelmed by Frieza, Gohan springs into action! Meanwhile, Vegeta devises a risky plan for transforming himself into a Super Saiyan!'),
    (3, 10, 'Frieza Saga', "Dende's Demise", 'Having reached his ultimate form, Frieza is determined to destroy the remaining Z-fighters one by one, but Vegeta boldly announces the end of Frieza’s tyrannical reign! Are Vegeta’s claims true? Has he become a Super Saiyan?'),
    (3, 11, 'Frieza Saga', 'The Renewed Goku', 'Despite his new powers, Vegeta proves no match for Frieza! Meanwhile, Goku’s time in the rejuvenation chamber is nearly complete! Can he reach the battlefield in time to save his friends?'),
    (3, 12, 'Frieza Saga', 'The End of Vegeta', 'Goku rejoins his friends on the battlefield, but not before Vegeta is defeated by Frieza! As the Saiyan Prince clings to life by a thread, he reveals the secrets of his violent past.'),
    (3, 13, 'Frieza Saga', 'The Ultimate Battle', 'Feeling a new sense of connection to the dwindling Saiyan race, Goku wages war on the monstrous Frieza! As the fight intensifies, Frieza directs his energy blasts at Namek itself, turning the planet into a lava-spewing war zone!'),
    (3, 14, 'Frieza Saga', 'Clash of the Super Powers', "Goku and Frieza continue their epic battle! An underwater attack puts Goku on top until Frieza traps him in an energy ball! It's fun and games for Frieza, but the exploding ball may prove deadly for Goku!"),
    (3, 15, 'Frieza Saga', "Frieza's Boast", 'Frieza vows to beat Goku without using his hands, but the mighty Saiyan soon makes the mosnter eat his words! Elsewhere, Captain Ginyu uses his Body Switch Technique on Bulma, leaving her trapped in the body of a frog!'),
    (3, 16, 'Frieza Saga', 'Bold and Fearless', "Captain Ginyu returns to the battlefield in Bulma's body! Can Piccolo, Krillin, and Gohan handle this Femme Fatale? Later, Frieza powers up to fifty percent of his maximum, and Goku finds himself completely outmatched!"),
    (3, 17, 'Frieza Saga', 'Embodiment of Fire', 'Goku’s powerful Kaio-Ken attack has no effect on Frieza, who is still only fighting with fifty-percent of his power! Just as it seems Frieza has won the battle, a dream-like vision helps Goku ascend to a higher level of power and strength!'),
    (3, 18, 'Frieza Saga', 'Trump Card', 'Once again, Goku is rescued by a vision! This time, Vegeta talks to Goku from beyond the grave to offer new hope and encouragement! But when Goku realizes that the battle against Frieza is futile, he turns to his last resort: the Spirit Bomb!'),
    (3, 19, 'Frieza Saga', 'Keep the Chance Alive!!', 'Yamcha, Tien, and Chiaotzu find themselves in serious trouble when the Ginyu Force invades King Kai’s planet! Meanwhile, as Frieza thwarts Goku’s efforts to gather energy for the Spirit Bomb, Piccolo must enter the battle!'),
    (3, 20, 'Frieza Saga', 'Power of the Spirit', 'Chaos erupts on King Kai’s planet as the Z-fighters battle the Ginyu Force! Back on Planet Namek, the life and death struggle between Piccolo and Frieza rages on, and Goku completes his Spirit Bomb!'),
    (3, 21, 'Frieza Saga', 'Transformed at Last', 'A victory celebration comes to a halt when Frieza reappears! With no reserves left, Goku watches helplessly as Frieza directs his fury at Piccolo and Krillin. Enraged by the loss of his friends, Goku undergoes a wild transformation!'),
    (3, 22, 'Frieza Saga', 'Explosion of Anger', 'Engulfed in golden light, Goku announces that he is now a Super Saiyan! Frieza is unimpressed – until the fighting begins! In a raging battle, Frieza is horrified when he realizes that Goku is now superior to him in every way!'),
    (3, 23, 'Frieza Saga', "Namek's Destruction?", 'Finding himself no match for Goku, Frieza attacks Planet Namek! Unable to react in time, Goku is forced to watch helplessly as the fiery blast rips through Namek’s core! Can anyone survive such incredible destruction?'),
    (3, 24, 'Frieza Saga', 'A Final Attack', 'With only minutes to go before the planet explodes, Frieza reaches his maximum power! Meanwhile, Gohan and Bulma race back to Goku’s spaceship. Can Goku defeat Frieza in time to rejoin his son and fly to safety?'),
    (3, 25, 'Frieza Saga', 'Approaching Destruction', 'The battle between Goku and Frieza rages on! Back on Earth, the seven Dragon Balls have been restored, but with Namek’s destruction imminent, can Kami and Mr. Popo summon the Eternal Dragon before it’s too late?'),
    (3, 26, 'Frieza Saga', 'Gohan Returns', 'Frieza’s victims have been wished back to life, but as they begin to rise, Goku falls – overwhelmed by Frieza’s devastating assault. Sensing his father’s defeat, Gohan rushes to the scene as the universe’s final hope.'),
    (3, 27, 'Frieza Saga', 'The Last Wish', 'Guru and the people of Namek have been brought back to life, and the dragon Porunga has reappeared to grant the last of three wishes. While a newly enraged Goku resumes his onslaught against the evil Frieza, Dende races to make the final wish!'),
    (3, 28, 'Frieza Saga', 'Duel on a Vanishing Planet', 'Goku chooses to stay behind and finish his fight with Frieza. With Namek set to explode any second, there seems no way for Goku to defeat Frieza and escape in time! Has the Super Saiyan made the greatest mistake of his life?'),
    (3, 29, 'Frieza Saga', 'Pathos of Frieza', 'Time grows short for Goku as each passing second brings Namek closer to ultimate destruction. As the Super Saiyan’s strength increases with every blow, it appears his epic battle with Frieza has at last reached its conclusion!'),
    (3, 30, 'Frieza Saga', 'Frieza Defeated!!', 'Frieza lashes out in a blind rage, launching a reckless volley of energy attacks. In the face of Goku’s superior power, the evil tyrant’s greatest fear has finally been realized: defeat at the hands of a Super Saiyan!'),
    (3, 31, 'Frieza Saga', 'Mighty Blast of Rage', 'Even after being sliced into pieces by his own energy disk, Frieza isn’t ready to release his stranglehold on the universe. With what little power he has left, Frieza fires a final energy blast after Goku as he leaves the battlefield!'),
    (3, 32, 'Frieza Saga', "Namek's Explosion... Goku's End?", 'Even though it looks like Goku is trapped on the exploding planet Namek, Dende has a good reason to celebrate: the Dragon Balls have the power to bring Goku back! But if that’s the case, why does everyone still look so sad?'),
    (3, 33, 'Frieza Saga', "Goku's Alive!!", 'It is a time of joyful reunions as old friends long absent are finally wished home with the Dragon Balls! Krillin and Yamcha are brought back from the spirit world, but Porunga, the Namekian dragon, has startling news about Goku!'),
    (4, 1, 'Androids Saga', 'The Heavens Tremble', "Gohan's going fishing, Krillin's found a girlfriend, and it looks as though peace has once again returned to the Earth. But a terrible evil lurks beneath this tranquil surface: Garlic Junior has escaped from the Dead Zone!"),
    (4, 2, 'Androids Saga', 'Black Fog of Terror', "With the help of the Spice Boys, Garlic Junior releases the Black Water Mist upon an unsuspecting world. As the dreaded fog spreads, so does Garlic Junior's control over the Earth!"),
    (4, 3, 'Androids Saga', "Battle in Kami's Lookout", 'As Piccolo attempts to hold off the Spice Boys and the infected Z Fighters, Gohan and Krillin race toward Kami’s Lookout to retrieve the one thing capable of reversing the effects of the Black Water Mist: the Sacred Water!'),
    (4, 4, 'Androids Saga', 'Fight with Piccolo', 'With Piccolo infected by the Black Water Mist and Kami trapped in a glass bottle, Garlic Jr. allows his Spice Boys to “have sport” with Earth’s heroic defenders. Will Spice’s energy blast finish off Krillin for good?'),
    (4, 5, 'Androids Saga', 'Call for Restoration', 'Krillin, after suffering a Spice Boys beating, attempts to free Kami and Mr. Popo, but he soon falls prey to the Black Water Mist. Gohan is the only hero left who can save the Earth, but can he do it with his two best friends against him?'),
    (4, 6, 'Androids Saga', 'Suicidal Course', 'Piccolo and Krillin spring their trap, revealing that they have pretended to be infected by the Black Water Mist! Enraged, Garlic Jr. transforms using the energy of the Makyo Star and warns that the Sacred Water’s effectiveness will soon expire.'),
    (4, 7, 'Androids Saga', 'Extreme Measures', 'Garlic Junior and his Spice Boys harness the evil power of the Makyo Star to become stronger than ever, but Gohan, Krillin, and Piccolo are ready to battle this new threat!'),
    (4, 8, 'Androids Saga', 'The World Awakens', 'In a last ditch effort to save his friends, Gohan launches an all out assault on Garlic Junior! Meanwhile, deep within the Lookout, Kami and Mr. Popo are under siege by the Former Guardians!'),
    (4, 9, 'Androids Saga', 'Brief Chance for Victory', 'Blinded by rage and desperate to destroy his enemies, Garlic Junior uses his power to open up the Dead Zone! With Piccolo and Krillin out of commission, Gohan is the only one left who can stop him!'),
    (4, 10, 'Androids Saga', "Krillin's Proposal", 'Even though peace has been restored on Earth, Krillin faces his toughest challenge ever: surviving a shopping trip with Maron! And it looks like she’s picking out a wedding dress! Are Krillin and Maron planning to tie the knot?'),
    (4, 11, 'Androids Saga', "Frieza's Counterattack", 'Gohan’s cracking the books, and his new tutor is cracking the whip! But study time is almost over, for a powerful evil is racing toward the Earth! Gohan’s worst fears have come to life: Frieza has survived!'),
    (4, 12, 'Androids Saga', 'The Mysterious Youth', 'The Earth faces its darkest hour as Frieza and his father King Cold rapidly approach! Without Goku to assist them, the Z-Fighters prepare to launch a desperate attack against the most powerful evil the universe has ever known!'),
    (4, 13, 'Androids Saga', 'Another Super Saiyan?', 'Frieza and King Cold descend upon the Earth, but a mysterious warrior has come to thwart their diabolical plot for revenge. Does this brash young hero have what it takes to stand up to these twin titans of evil?'),
    (4, 14, 'Androids Saga', 'Welcome Back Goku', "After defeating Frieza and King Cold, the mysterious stranger announces the exact time and place of Goku's arrival on Earth. Can this young Super-Saiyan really predict the future?! Gohan and the others are determined to find out!"),
    (4, 15, 'Androids Saga', 'Mystery Revealed', 'After testing Goku in combat, the mysterious stranger reveals his true identity! What does his timely arrival mean?! In a startling conversation with Goku, this powerful hero from the future tells all!'),
    (4, 16, 'Androids Saga', "Goku's Special Technique", 'The future has been written – or has it? That’s what Goku and the rest of the Z-Fighters must decide as they hear Trunks’ ominous warning. The Androids are coming! And they just might be bringing the end of the world with them!'),
    (4, 17, 'Androids Saga', 'Z Warriors Prepare', 'Gohan learns some new tricks, Vegeta pushes himself to the breaking point, and Yamcha struggles just to keep up as everyone prepares to face the looming Android menace! But will all their preparations be enough?'),
    (4, 18, 'Androids Saga', "Goku's Ordeal", 'ChiChi wants a car! Goku and Piccolo take a day off from training to enroll in driving school. These two mighty warriors may be the Earth’s only chance for survival, but what are the chances they’ll learn how to parallel park?'),
    (4, 19, 'Androids Saga', 'The Androids Appear', 'Three years have come and gone, and the day of reckoning has finally arrived! The Androids are here, and they’re wreaking havoc on an unsuspecting city! Goku and his friends must now put their training to the test!'),
    (4, 20, 'Androids Saga', 'A Handy Trick', 'Yamcha is held at the mercy of the ruthless Android 20, and Goku and the others must race to help their friend. Believing their power to be far superior, the Androids tempt Goku’s rage by leveling half of the city!'),
    (4, 21, 'Androids Saga', 'Double Trouble for Goku', 'The battle with the Androids begins as Goku launches an all out assault against Android 19. The Super Saiyan seems to have the fight under control, but something is about to go horribly wrong!'),
    (4, 22, 'Androids Saga', 'Upgrade to Super Saiyan', 'Attacked from within by a crippling virus, Goku is helpless against the maniacal Android 19. But just when it looks like the end for Goku, Vegeta appears on the scene! And he’s got a few big surprises in store for the Androids!'),
    (4, 23, 'Androids Saga', 'The Secret of Dr. Gero', 'In his first fight as a Super Saiyan, Vegeta takes control of the battlefield and defeats Android 19 in convincing fashion! Unwilling to share 19’s fate, Android 20 runs for cover in the mountains!'),
    (4, 24, 'Androids Saga', 'More Androids?!', 'Vegeta, Piccolo, and Gohan lead an exhaustive search through the mountains for Android 20. But the hunters are also the hunted! Android 20 lurks in the shadows, ready to strike, and it looks like Piccolo is his first target!'),
    (4, 25, 'Androids Saga', 'Follow Dr. Gero', 'Our heroes make a startling discovery: Android 20 is none other than Dr. Gero himself! Before they can act on this new knowledge, the diabolical doctor flees to his secret laboratory, where he intends to awaken more killer androids!'),
    (4, 26, 'Androids Saga', 'Nightmare Comes True', 'The race is on, as the Z-Fighters search frantically for Dr. Gero’s hidden laboratory! But rather than stop the androids before they’re activated, Vegeta wants a challenge! Despite Trunks’ warning, he chooses to fight the androids alone'),
    (4, 27, 'Androids Saga', "Goku's Assassin", 'Dr. Gero escapes to his mountain hideout and brings his killer androids to life. Without the help of Goku, all hope seems lost. Dr. Gero appears one step closer to ultimate vengeance, but his evil creations have a vendetta of their own!'),
    (4, 28, 'Androids Saga', 'Deadly Beauty', 'Vegeta and Android 18 have a showdown on the highway. Trunks and the others are there to help, but the Saiyan prince insists on fighting his opponent man-to-android! Will Vegeta’s overconfidence be his undoing?'),
    (4, 29, 'Androids Saga', 'No Match for the Androids', 'In an earthshaking battle, the beautiful Android 18 brings Vegeta to his knees. But before she can deliver the final blow, Trunks steps in to help. Soon an all out war between good and evil begins, and the androids have the upper hand.'),
    (4, 30, 'Androids Saga', 'Last Ditch Effort', 'Vegeta, Trunks, Tien, and Piccolo realize a grim truth: unless they can increase their powers quickly, they’ll have no chance against the androids. In a drastic move, Piccolo flies to Kami’s Lookout and makes a most unexpected proposal!'),
    (4, 31, 'Androids Saga', 'Closing In', 'The androids hit the road in pursuit of Goku, but they’re delayed by some hyperactive hoodlums. Krillin and Trunks race to move Goku to a safer hiding place, and Kami wrestles with Piccolo’s difficult offer.'),
    (4, 32, 'Androids Saga', 'Unwelcome Discovery', 'The Z-fighters retreat to Master Roshi’s house to plan their next move. Meanwhile, Bulma makes a startling discovery: the wreckage of a second time capsule! Where did it come from, and more importantly, who was in it?'),
    (5, 1, 'Cell Saga', 'Seized with Fear', 'Trunks and Krillin join Bulma at the crash site of the mysterious time capsule and find an eerie clue: the shell of a large, locust-like creature! Whatever arrived in the time capsule isn’t human, and it’s on the loose!'),
    (5, 2, 'Cell Saga', 'The Reunion', 'An insect-like monster threatens to turn Gingertown into a ghastly graveyard! In response to this new menace, Kami fuses with Piccolo, and the resulting Super Namekian flies to Gingertown for a showdown of epic proportions!'),
    (5, 3, 'Cell Saga', 'Borrowed Powers', 'Gingertown becomes a battlefield as Piccolo confronts Cell. This monster from the future gains his strength by sucking the life out of his victims! But that’s not the creature’s only talent. He also knows the Kamehameha Wave!'),
    (5, 4, 'Cell Saga', 'His Name is Cell', 'Heavily-armored tanks fail to halt Cell’s rampage, and now it’s up to Piccolo to stop the monster! As the Namekian fights for survival, Cell reveals that he’s actually an android, the ultimate achievement of Dr. Gero!'),
    (5, 5, 'Cell Saga', "Piccolo's Folly", 'Piccolo cleverly distracts Cell long enough to regenerate his arm. The Namekian is ready for another round, and Krillin and Trunks have arrived to provide backup! With the odds mounting against him, Cell makes a tactical decision.'),
    (5, 6, 'Cell Saga', 'Laboratory Basement', 'With hopes of saving the future, Trunks and Krillin race to destroy Dr. Gero’s lab. Meanwhile, Piccolo and Tien search for the elusive Cell. But how can they stop an enemy who knows their every move?'),
    (5, 7, 'Cell Saga', 'Our Hero Awakes', 'In South City, Cell plows through more civilians and accidentally runs into Krillin! Goku finally gets back on his feet, but with Cell and the other androids in full stride, can the Saiyan hero still make a difference?'),
    (5, 8, 'Cell Saga', 'Time Chamber', 'As Cell continues his deadly march, Goku hatches a plan to squeeze a year’s worth of training into just one day! Back at Master Roshi’s, the android trio arrives looking for Goku! Can Piccolo hold them off until the Saiyans return?'),
    (5, 9, 'Cell Saga', 'The Monster is Coming', 'Behind the closed doors of the Hyperbolic Time Chamber, Vegeta and Trunks struggle to push past the level of Super Saiyan! Down on Earth, Piccolo challenges Android 17 to a battle!'),
    (5, 10, 'Cell Saga', "He's Here", 'Stronger than ever after fusing with Kami, Piccolo leads the attack against the androids! It looks like the Super Namekian has things under control until Cell arrives on the battlefield! Can anyone stop this hideous monster?!'),
    (5, 11, 'Cell Saga', 'Up to Piccolo', 'Just as Cell is about to absorb Android 17, Piccolo bravely steps in and foils the monster’s plan! Does the Super Namekian really have a chance at stopping Cell on his own?! Or is he simply putting off the inevitable?'),
    (5, 12, 'Cell Saga', 'Silent Warrior', 'When Android 16 claims to be as strong as Cell, it seems like a wild boast! But after he launches an offensive that throws Cell against the ropes, it becomes clear that the big android has the power to back up his words!'),
    (5, 13, 'Cell Saga', 'Say Goodbye, 17', 'It’s android against android as 16 clashes with Cell. Android 16 is the stronger fighter, but Cell is far too driven to be stopped now! With an underhanded attack, Cell moves one step closer to his gruesome transformation!'),
    (5, 14, 'Cell Saga', 'Sacrifice', 'With an onslaught of psychic blasts, Tien gives Androids 16 and 18 a chance to escape, but the powerful attack rapidly drains his strength. Tien may have saved the androids, but can he save himself?'),
    (5, 15, 'Cell Saga', 'Saiyans Emerge', 'Trunks and Vegeta emerge from the time chamber after a year of intense training. Goku and Gohan are next into the room, but with Cell nearing his ultimate form, can the fighters afford to wait another day?'),
    (5, 16, 'Cell Saga', 'Super Vegeta', 'Cell obliterates a chain of islands in search of Android 18! Vegeta, fresh from the time chamber, is ready to test his new strength against the monster, but is he really stronger than a Super Saiyan?'),
    (5, 17, 'Cell Saga', 'Bow to the Prince', 'It’s show-and-tell for Vegeta as he demonstrates how much difference a year of training can make! Meanwhile, back in the time chamber, Gohan struggles to become a Super Saiyan.'),
    (5, 18, 'Cell Saga', 'Hour of Temptation', 'Vegeta quickly pounds Cell six feet into the ground! With his back against the wall, the monstrous android attacks Vegeta’s weakest point: his arrogance! Can the Saiyan Prince resist Cell’s tempting challenge?'),
    (5, 19, 'Cell Saga', "Krillin's Decision", 'With beautiful Android 18 in his sights, Krillin clutches the controller that will shut her down forever. But when the moment arrives, the little man hesitates! All the while, Cell looms overhead, hungry for perfection!'),
    (5, 20, 'Cell Saga', 'The Last Defense', 'With the remote control smashed, Krillin and Trunks must save Android 18 from Cell’s power-hungry grasp. But Vegeta has other plans in mind. Will trunks attack his own father to save humanity?'),
    (5, 21, 'Cell Saga', 'Cell is Complete', 'The earth’s greatest fear has come true: Cell is complete! Can anyone stop the android nightmare in his final, perfect form? As the heroes nervously line up, a glimmer of hope shines from above. Gohan is a Super Saiyan!'),
    (5, 22, 'Cell Saga', 'Vegeta Must Pay', 'After allowing Cell to reach his final form, Vegeta is ready for the challenge he was promised. But as Cell easily deflects the Saiyan’s every blow, it’s clear that Vegeta has more on his hands than he bargained for!'),
    (5, 23, 'Cell Saga', 'Trunks Ascends', 'Tapping into the deepest wells of his energy, Vegeta summons one last attack: the Final Flash! Meanwhile, Trunks struggles to decide whether or not to help his father. Vegeta’s pride is at stake, but so is his life!'),
    (5, 24, 'Cell Saga', 'Saving Throw', 'Vegeta lies unconscious after his battle with Cell, and Trunks unleashes his hidden powers to save his father’s life. With Goku and Gohan still training, Trunks is the only person standing in the evil android’s way.'),
    (5, 25, 'Cell Saga', 'Ghosts from Tomorrow', 'Trunks vows to stop the future from repeating itself; Cell can’t wait for the future to unfold. It’s all up for grabs as the two warriors prepare for battle. Only one future will survive. Whose will it be?'),
    (5, 26, 'Cell Saga', 'The Cell Games', 'Realizing that his powers are no match for his opponent, Trunks accepts defeat, only to be given a second chance when Cell proposes a tournament! Is Cell really interested in competition, or does he have a sinister motive?'),
    (6, 1, 'Cell Games Saga', 'What is the Tournament?', 'While Trunks tells the others of Cell’s plans to hold a tournament, the diabolical android begins his preparations for the competition by constructing a fighting arena. Do the Z-Fighters have a chance, or is this a contest that only Cell can win?'),
    (6, 2, 'Cell Games Saga', 'The Doomsday Broadcast', 'Cell breaks into showbiz, literally! The sinister android hijacks a television station in order to announce his "Cell Games" to the world! But are there any challengers left with the strength and courage to get into the ring?'),
    (6, 3, 'Cell Games Saga', 'Meet Me in the Ring', 'Panicked Earthlings flee their homes to escape Cell’s wrath, but all hope is not lost! Back at the Lookout, Goku and Gohan finally emerge from the Time Chamber. After a quick trip to size up the competition, Goku is ready to battle Cell!'),
    (6, 4, 'Cell Games Saga', 'No Worries Here', "With nine days until Cell's tournament begins, Vegeta, Piccolo, and Trunks plan to return to the Hyperbolic Time Chamber. But Goku decides that he and Gohan have had enough training! What does Goku know that the others don't?"),
    (6, 5, 'Cell Games Saga', 'A Girl Named Lime', "Gohan stumbles upon a village that has retreated to a nearby shelter, and when he discovers that the owner of the shelter is capitalizing on the villagers' fear of Cell, he comes up with a Super Saiyan solution to the problem!"),
    (6, 6, 'Cell Games Saga', 'Memories of Gohan', "As the Cell Games draw near, Goku enjoys his remaining time with friends and family! First he fishes with Krillin, then he strolls down memory lane with Chichi, and finally it's time for a very special boy to blow out the candles!"),
    (6, 7, 'Cell Games Saga', 'A New Guardian', 'When the Royal Military foolishly tries to stop Cell with ordinary weapons, the attack quickly becomes a suicide mission! Goku is determined to revive the fallen soldiers, but that will require new Dragon Balls!'),
    (6, 8, 'Cell Games Saga', "Dende's Dragon", 'With help from King Kai, Goku travels to Namek to recruit a new guardian for the Earth! Most of the Namekians refuse the offer, but there’s one little guy who can’t wait to go! Dende is back, and he’s going to create a new Dragon!'),
    (6, 9, 'Cell Games Saga', 'The Puzzle of General Tao', 'Goku comes face to face with an old adversary: General Tao! The search for the Dragon Balls led Goku to the aging general, but unless the Super Saiyan can solve the crafty villain’s puzzle, the search may end in vain!'),
    (6, 10, 'Cell Games Saga', 'The Games Begin', 'The wait is over, and the Cell Games are ready to begin! The Z-Fighters arrive ringside, only to discover another challenger already on the scene. It’s none other than World Martial Arts Champion, Mr. Satan!'),
    (6, 11, 'Cell Games Saga', 'Losers Fight First', 'Caroni and Pirozhki, Mr. Satan’s top students, make a spectacular entrance to the ring, but are they really ready to rumble with Cell? Don’t miss a minute of the fun, because this fight could be over fast!'),
    (6, 12, 'Cell Games Saga', 'Goku vs. Cell', 'The main event begins! Now free of distraction, Goku steps into the ring to face Cell. The Earth shakes and the heavens tremble as these mighty super warriors collide! And that’s just the warm up!'),
    (6, 13, 'Cell Games Saga', "Cell's Bag of Tricks", 'Cell attacks Goku with a dazzling array of moves: the Destructo Disk, the Special Beam Cannon, even the Kamehameha Wave! So far, Goku has been able to match Cell blow for blow, but how will the Super Saiyan fare against such a lethal arsenal?'),
    (6, 14, 'Cell Games Saga', 'No More Rules', 'As the battle intensifies, Cell quickly grows tired of the rules he created for the tournament. With a flick of his finger, the Android destroys the ring, instantly turning the Cell Games into a deadly fight to the finish!'),
    (6, 15, 'Cell Games Saga', 'The Fight is Over', 'Goku blasts Cell with a Kamehameha Wave that reduces the android to a pile of cinders, but his triumph is short-lived. The monster shows his amazing resilience by fully regenerating himself!'),
    (6, 16, 'Cell Games Saga', 'Faith in a Boy', 'After surrendering to Cell, Goku names the next challenger to enter the Cell Games: Gohan! Goku has supreme faith in his son’s abilities, but the young Saiyan will need a lot more than his father’s confidence if he’s going to survive!'),
    (6, 17, 'Cell Games Saga', "Gohan's Desperate Plea", 'The fight between Gohan and Cell intensifies, but the villain’s attacks seem to have no effect on the boy! Could the young hero really have the power to defeat the evil android once and for all?'),
    (6, 18, 'Cell Games Saga', 'Android Explosion', 'Cell is determined to unleash Gohan’s full potential, but the boy refuses to fight, prompting the android to torture Gohan’s friends instead! Next, Cell does the unthinkable by spawning miniature Cells to attack the Z-Fighters!'),
    (6, 19, 'Cell Games Saga', 'Cell Juniors Attack!', 'Gohan boils with rage as the Cell Juniors wreak havoc on the Z-Fighters. The boy struggles to resist the urge to fight, but he’s a powder keg waiting to explode, and Android 16 appears ready to light the fuse!'),
    (6, 20, 'Cell Games Saga', 'The Unleashing', 'Spurred by Android 16’s dying words, Gohan’s hidden power is finally unleashed! With his new strength and speed, Gohan easily destroys the wicked Cell Juniors, but his sights are set on a bigger target!'),
    (6, 21, 'Cell Games Saga', 'The Unstoppable Gohan', 'Cell’s desire for battle turns into a nightmare as Gohan unleashes the full fury of his strength. The evil android powers up to his maximum level, but will it be enough to spare him from the wrath of Super Saiyan?'),
    (6, 22, 'Cell Games Saga', "Cell's Mighty Breakdown", 'Gohan’s Super Saiyan strength appears to have no limit, and the young hero delivers a blow so severe it causes Cell to cough up Android 18! As the monster wears down, Gohan prepares to end the battle once and for all!'),
    (6, 23, 'Cell Games Saga', "A Hero's Farewell", 'Clearly overmatched by Gohan, Cell initiates his last line of defense: a self-destruct program that will blow up the entire planet! With only seconds to spare, Goku risks everything to transport Cell away from the Earth.'),
    (6, 24, 'Cell Games Saga', 'Cell Returns!', 'The nightmare continues! Cell explodes, but a particle of his nucleus survives the blast, providing all the android needs to regenerate himself! Restored to his ultimate form, Cell returns to the Earth more powerful than ever!'),
    (6, 25, 'Cell Games Saga', "The Horror Won't End", 'After easily dispensing of both Trunks and Vegeta, Cell announces a new plan. First, he’ll destroy the Earth, and after that, the Universe will be his next target! Can this weapon of ultimate destruction be stopped?'),
    (6, 26, 'Cell Games Saga', 'Save the World', 'The final showdown begins! While Goku telepathically coaches Gohan from the Other World, the Z-Fighters jump in for a five-sided attack! Gohan has the potential inside him, but can Goku show him how to unlock it?'),
    (6, 27, 'Cell Games Saga', "Goku's Decision", 'Cell is finally defeated, but the Z-Fighters still have much to resolve! Can they make it to the Lookout in time to heal the badly-injured Gohan? Is Android 18 still a threat? And can our heroes find a way to bring back Goku?'),
    (6, 28, 'Cell Games Saga', 'One More Wish', "After Goku’s decision to stay in the after-world, Krillin uses the final wish to save Android 18, but does he have the courage to reveal his true feelings? And is anyone brave enough to break the news of Goku's passing to Chichi?!"),
    (6, 29, 'Cell Games Saga', 'Free the Future', 'Peace and order have been restored on Earth in the present, but Trunks’ future world is still a place of darkness and despair! Once he arrives home, the future will be forever changed!'),
    (7, 1, 'World Tournament Saga', 'Warriors of the Dead', 'When Goku hears about a martial arts master known as the Grand Kai, he rushes to meet him for a lesson! Meanwhile, Cell, Frieza, King Cold and the Ginyu Force have teamed up to take control of Other World!'),
    (7, 2, 'World Tournament Saga', 'Tournament Begins', 'Goku must train for 10,000 years before he can study under the Grand Kai! But when the West, South, and East Kai’s decide to hold an Other World Tournament, Goku gets his chance! All he has to do is defeat the greatest fighters of all time!'),
    (7, 3, 'World Tournament Saga', 'Water Fight', "The Other World Tournament advances to the Quarter-Finals, and the battles are out of this world! Goku's opponent, Arqua, appears to be a wimp, but things change quickly when he transforms the entire ring into water!"),
    (7, 4, 'World Tournament Saga', 'Final Round', "Goku advances to the final round of the tournament where he will face the warrior Pikkon! Sparks of energy fly as the brawlers battle for the title! When Pikkon reveals a Piccolo-like secret, Goku must up the ante! It's Super Saiyan time!"),
    (7, 5, 'World Tournament Saga', 'Goku vs. Pikkon', "Goku may be a Super Saiyan, but can he withstand Pikkon's unbelievable Thunder Flash Attack?! And that's not all! While Goku's been fighting in Other World, seven years have passed on Earth, Gohan is now a teenager!"),
    (7, 6, 'World Tournament Saga', 'Gohan Goes to High School', 'On his first day of high school, Gohan stops a truckload of bank robbers by turning Super Saiyan. Now, the city can\'t stop talking about this mysterious “Gold Fighter!” Can Gohan get through class without revealing his secret identity?'),
    (7, 7, 'World Tournament Saga', 'I am Saiyaman', 'Afraid he’ll be recognized by his classmates, Gohan gets Bulma to design a retractable super-hero costume that he can activate in an instant. Say goodbye to Gohan – and hello to Saiyaman!'),
    (7, 8, 'World Tournament Saga', "Gohan's First Date", "Gohan thinks being a super-hero is a snap until a pretty girl named Angela discovers his secret. When Angela threatens to tell all unless he goes on a date with her, Gohan's life suddenly becomes more complicated than ever!"),
    (7, 9, 'World Tournament Saga', 'Rescue Videl', "When the Red Shark Gang kidnaps the mayor and demands a showdown with Mr. Satan, it's Videl who answers the challenge. Gohan knows Videl is in over her head, but he can't leave his classroom to help her without blowing his cover!"),
    (7, 10, 'World Tournament Saga', 'Blackmail', 'When a greedy circus promoter kidnaps a baby dinosaur, all he sees are dollar signs! Little does he know, that the dinosaur is a close, personal friend of the Great Saiyaman!'),
    (7, 11, 'World Tournament Saga', "I'll Fight Too!", 'Lights! Camera! Action! The Great Saiyaman is about to become a movie star! But the hero’s brush with stardom better not take long, because he has to hurry up and tell all of his old friends the big news: Goku’s coming back!'),
    (7, 12, 'World Tournament Saga', 'The Newest Super Saiyan', 'While training for the upcoming tournament, Gohan discovers that Goten has already reached the level of Super Saiyan! Sparks fly when the brothers spar, but the main event happens when Videl meets Chichi for the first time!'),
    (7, 13, 'World Tournament Saga', 'Take Flight Videl', 'With the Tournament fast approaching, Videl and Goten must learn to fly! Miles away, Vegeta holds a training session of his own, and his young son, Trunks, has a big surprise in store for him'),
    (7, 14, 'World Tournament Saga', 'Gather For the Tournament', "Videl learns to fly, and Gohan and Goten do some last minute honing of their Super Saiyan skills. On the island where the tournament will be held, a special guest arrives! What do you say to a hero who's been dead for seven years?!"),
    (7, 15, 'World Tournament Saga', 'Camera Shy', 'High school jock, Sharpner, discovers his crush, Videl, has her heart set on the mysterious Great Saiyaman! Refusing to be replaced, Sharpner vows to ruin the caped fighter by unmasking his true identity and capturing it on film!'),
    (7, 16, 'World Tournament Saga', 'The World Tournament', 'The action begins as the World Martial Arts Tournament opens with the Junior Division! Thirty-five young fighters vie for the prize, but the matches prove to be more comedy than competition – until Trunks steps into the ring!'),
    (7, 17, 'World Tournament Saga', 'Trunks vs. Goten', "Goten and Trunks breeze through the Junior Division of the tournament until they find themselves going head-to-head in the finals! Who will win this exciting match? This is one championship fight you won't want to miss!"),
    (7, 18, 'World Tournament Saga', 'Best of the Boys', 'The match for the Junior Division World Championship continues as Goten and Trunks battle for the title! The winner of this final joust becomes the new World Champion! Can Goten outwit the cunning Trunks?'),
    (7, 19, 'World Tournament Saga', 'Big Trouble, Little Trunks', "After winning the championship, Trunks fights an exhibition match against Mr. Satan! Can the Champ hold on to his reputation as the world's strongest fighter? Meanwhile, two mysterious figures reveal themselves to Goku!"),
    (7, 20, 'World Tournament Saga', 'Who Will Fight Who?', 'Trunks and Gohan infiltrate the adult competition at the tournament by donning the disguise of Mighty Mask. The pairings for the day’s matches are selected. The first to fight: Krillin vs. Pintar, a man easily ten times Krillin’s size!'),
    (7, 21, 'World Tournament Saga', 'Forfeit of Piccolo!', 'Piccolo stuns the crowd by surrendering to his mysterious opponent before the first punch is thrown! Next into the ring is Videl, who must face the enormous Spopovitch. Will she be able to handle such a large job?'),
    (7, 22, 'World Tournament Saga', 'A Dark and Secret Power', 'Videl takes to the ring for what is expected to be an easy victory over Spopovitch. She hits the towering brute with everything she’s got, but her attacks have no effect. It seems Spopovitch is possessed by a supernatural power!'),
    (7, 23, 'World Tournament Saga', 'Videl is Crushed', 'To everyone’s horror, Spopovitch delays his inevitable victory for the purposes of torturing Videl! It appears the muscle-bound thug isn’t going to stop until he kills her! Will Videl make it out of the ring alive?'),
    (7, 24, 'World Tournament Saga', 'Identities Revealed', 'Gohan’s identity is finally discovered as he takes his place on the tournament floor, but he has bigger things to worry about. His opponent, Kibito, is determined to see him transform into a Super Saiyan!'),
    (7, 25, 'World Tournament Saga', 'Energy Drain', 'When Gohan transforms into a Super Saiyan, Spopovitch and Yamu spring into action! Armed with a mysterious energy-draining device, the pair launch an attack on the golden-haired teen.'),
    (8, 1, 'Majin Buu Saga', "The Wizard's Curse", 'The Z-Fighters race to stop Babidi’s cronies from delivering the pure energy that will be used resurrect the dreaded Majin Buu. Will they find Babidi’s hidden spaceship in time?'),
    (8, 2, 'Majin Buu Saga', 'King of the Demons', 'Piccolo and Krillin are turned to stone by Dabura! Determined to save their friends, Goku, Gohan, and Vegeta board Babidi’s ship only to find themselves trapped! Can they save their friends and find their way out?'),
    (8, 3, 'Majin Buu Saga', 'Vegeta Attacks', 'At each stage of Babidi’s ship, Goku, Gohan, and Vegeta must face a fearsome warrior, each more powerful than the last. There’s no room for error! Even the tiniest mistake will enable Babidi to steal their energy for Majin Buu!'),
    (8, 4, 'Majin Buu Saga', 'Next Up, Goku', 'Babidi unleashes his monster Yakon to steal the Z-Fighters’ energy for Majin Buu. The battle at Stage Two is sure to be intense, as Yakon is one of the most fearsome creatures in the universe!'),
    (8, 5, 'Majin Buu Saga', 'Battle Supreme', 'At the World Martial Arts Tournament, the five remaining competitors enter the ring for an all-out Battle Royale! The fists fly as Number 18, Mighty Mask, and Mr. Satan duke it out to decide who will be the next Champion of the World!'),
    (8, 6, 'Majin Buu Saga', 'Eighteen Unmasks', 'The battle heats up as Number 18 and Mighty Mask take their fight to the skies! Number 18 gives it everything she’s got, but her attacks prove useless against her masked opponent. Could she find the edge she needs to win?'),
    (8, 7, 'Majin Buu Saga', 'Pay to Win', 'As the final bout of the tournament continues, Number 18 throws the defending champ for a loop by offering to throw the fight! Meanwhile, Babidi has selected his warrior for Stage 3: Dabura, King of the Demon World!'),
    (8, 8, 'Majin Buu Saga', 'Heart of a Villain', 'The intense battle between Gohan and Dabura rages on, but just as the Stage 3 clash reaches a heated peak, Dabura stops the fight! Why has the evil giant conceded, and what is the great discovery he claims to have made?'),
    (8, 9, 'Majin Buu Saga', 'The Dark Prince Returns', 'In an all-out assault against Vegeta, Babidi uses his power to undo the unsuspecting Prince from within! Vegeta is stripped of his good qualities by the wicked wizard, and becomes the heartless warrior that he once was!'),
    (8, 10, 'Majin Buu Saga', "Vegeta's Pride", 'Evil Vegeta gives Goku an ultimatum: fight – or watch him annihilate more innocent lives! Goku vows to settle the score between them once and for all, but the Supreme Kai steps between the Saiyans with a bold declaration!'),
    (8, 11, 'Majin Buu Saga', 'The Long Awaited Fight', 'The battle between Goku and Vegeta has begun! With Babidi’s magic enhancing his already incredible strength, Vegeta matches Goku move for move, but every blow the Saiyan Prince lands is a boost for Majin Buu!'),
    (8, 12, 'Majin Buu Saga', 'Magic Ball of Buu', 'With the fight between Goku and Vegeta supplying vast quantities of energy for Majin Buu, there’s not a moment to lose! Can Gohan muster up the strength to stop the evil wizard before it’s too late?'),
    (8, 13, 'Majin Buu Saga', 'Buu is Hatched!', 'The seal encasing Buu is finally broken! Supreme Kai insists on retreat, but Gohan refuses, launching an incredible series of energy attacks. When the shell opens, nothing is inside! Gohan, however, knows it’s no time to celebrate.'),
    (8, 14, 'Majin Buu Saga', 'The Losses Begin', 'With his big pink belly and infantile behavior, Buu doesn’t fit the bill of a galaxy destroyer – until he hurls Dabura into a cliff with a single blow! Gohan senses a limitless power, and the Supreme Kai insists this is the end!'),
    (8, 15, 'Majin Buu Saga', 'The Terror of Majin Buu', 'Supreme Kai must use his unique fighting powers to keep Buu at bay – or lose his life! One mile away, Goten and Trunks stumble upon Piccolo, still frozen in stone, and accidentally shatter him to pieces! And there’s more! The King of Demons returns!'),
    (8, 16, 'Majin Buu Saga', 'Meal Time', 'Free from the grip of Babidi, Vegeta decides to seek his revenge by destroying the monster Majin Buu. Assuming Gohan to be a victim of the voracious villain, the Super Saiyan goes ballistic. Can Vegeta bring down Buu?'),
    (8, 17, 'Majin Buu Saga', "The Warrior's Decision", 'With Goku and Gohan missing in action, it’s up to Vegeta to end Majin Buu’s reign of terror. The Saiyan prince gives it his all, but Buu’s powers may be more than he can handle!'),
    (8, 18, 'Majin Buu Saga', 'Final Atonement', 'Trunks and Goten save Vegeta from a savage beating, but the prideful prince is determined to destroy Majin Buu by himself. Vegeta is prepared to risk everything to defeat this foe, but is he really ready to give up his own life?'),
    (8, 19, 'Majin Buu Saga', 'Evil Lives On', 'Majin Buu’s flesh is scattered on the battlefield, but his mystical power is rebuilding the monster into one deadly piece! Babidi is recovering, too, having narrowly survived Piccolo’s attack!'),
    (8, 20, 'Majin Buu Saga', 'Find the Dragon Balls', 'Anxious to undo the massacre caused by Vegeta, Bulma and the others search frantically for the seven Dragon Balls! Meanwhile, the injured Goku finally awakens, and Dende uses his healing powers to bring him back to speed!'),
    (8, 21, 'Majin Buu Saga', 'Revival', 'Goku hatches a plan for defeating Majin Buu: Fusion! By joining two fighters of equal size and strength, an entirely new fighter can be created. But only one such pair remains – Goten and Trunks! Can the young half-Saiyans save the world?'),
    (8, 22, 'Majin Buu Saga', 'Global Announcement', 'Babidi seeks vengeance against Piccolo, Goten, and Trunks! Plastering images on everyone’s mind, Babidi threatens to terrorize humanity until the trio is brought forward! Meanwhile, Gohan is taken to Supreme Kai’s world!'),
    (8, 23, 'Majin Buu Saga', 'Learn to Fuse', 'Goku begins training Goten and Trunks in the art of Fusion. Meanwhile, Gohan, having been healed in Supreme Kai’s world, tries to remove the legendary Z-Sword to use in the fight against Majin Buu!'),
    (8, 24, 'Majin Buu Saga', 'The Z Sword', 'Majin Buu launches into a feeding frenzy, transforming an entire town’s population into chocolate! Gohan draws the ancient Z-Sword, Goku struggles to teach Goten and Trunks the art of Fusion, and an unlikely hero is asked to join the fight!'),
    (8, 25, 'Majin Buu Saga', 'Race to Capsule Corp.', 'As Goten and Trunks train to stop the vicious Majin Buu, Idasa’s jaded mother tells Babidi exactly where Trunks lives! The Z-Fighters must now find a way to stop the evil wizard before he reaches Capsule Corp!'),
    (8, 26, 'Majin Buu Saga', 'Super Saiyan 3?!', 'Trunks searches frantically for the lost dragon radar, and Goku powers-up to an unimaginable level: Super Saiyan 3! Will this newfound strength be enough to stop Majin Buu from destroying West City?'),
    (8, 27, 'Majin Buu Saga', "Buu's Mutiny", 'Goku uses his new Super Saiyan 3 abilities to combat the evil Majin Buu, buying Trunks the time he needs to locate the missing Dragon Radar. But now that Goku has started the fight, he may not be able to escape!'),
    (8, 28, 'Majin Buu Saga', 'The Fusion Dance', 'Liberated from his master, Majin Buu becomes even more destructive than before, wiping out entire cities in mere seconds! Earth’s only hope now rests on the shoulders of two young warriors: Goten and Trunks!'),
    (8, 29, 'Majin Buu Saga', "Goku's Time is Up", 'Tensions rise for Goten and Trunks as their duel with Majin Buu approaches. Meanwhile, Buu prepares for the upcoming battle by building himself a home! Elsewhere, Goku bids a poignant farewell as he finally returns to Other World.'),
    (8, 30, 'Majin Buu Saga', 'Return to Other World', 'While Trunks and Goten continue their quest to perfect the Fusion Technique, Gohan seeks to master the Z-Sword. Back on Earth, an encounter with a blind boy reveals that there is another side to the belligerent Buu!'),
    (8, 31, 'Majin Buu Saga', 'Out From the Broken Sword', 'When Gohan’s intense training breaks the legendary Z-Sword, all hope seems lost until Old Kai emerges and from the legendary weapon. Who is this aged fellow, and does he really have the incredible power he claims to possess?'),
    (8, 32, 'Majin Buu Saga', 'Gotenks is Born', 'After many comical misfires, Trunks and Goten finally perfect the Fusion technique, and Gotenks is born! Defying Piccolo’s command, the super-kid immediately leaves to go fight Majin Buu! Is Gotenks ready for the fight of his young life?'),
    (8, 33, 'Majin Buu Saga', 'Unlikely Friendship', 'As Majin Buu continues to terrorize humanity, a lone savior appears: Mr. Satan! His Megaton punch won’t be enough to stop the monster, but this unlikely hero may have a few surprises in store for Buu!'),
    (8, 34, 'Majin Buu Saga', 'I Kill No More', 'While the Z-Fighters continue training in preparation for their battle with Majin Buu, Mr. Satan devises some sneakier plans to take the villain down. But will he even need to carry them out? Is Majin Buu having a change of heart?'),
    (9, 1, 'Kid Buu Saga', 'The Evil of Men', 'When Mr. Satan inspires Majin Buu to give up his evil ways, it seems the professional pretender has really saved the world! But when a deranged madman suddenly spoils Buu’s good mood, the pink terror goes on another rampage!'),
    (9, 2, 'Kid Buu Saga', 'Buu Against Buu', 'The Battle of the Buus begins as Majin Buu fights his evil counterpart! The good Buu gets a taste of his own medicine when he’s turned into chocolate! Evil Buu gobbles him up, and a horrible transformation takes place! Who is this radical new Buu?'),
    (9, 3, 'Kid Buu Saga', 'Empty Planet', 'When the new and improved Majin Buu makes a surprise visit to the Lookout to challenge Gotenks, every second becomes a test of survival! And where are Trunks and Goten during the chaos that erupts?... Sound asleep, of course!'),
    (9, 4, 'Kid Buu Saga', 'Time Struggle', 'Before he can unleash his fury on the remaining Z-Fighters, Majin Buu is coaxed into the Hyperbolic Time Chamber. Inside, Trunks and Goten are training diligently, but will they have enough time to perfect their new moves before Majin Buu arrives?'),
    (9, 5, 'Kid Buu Saga', 'Super Moves of Gotenks', 'The long awaited rematch between Majin Buu and Gotenks begins! But when Gotenks’ fighting techniques come up short, he is forced to improvise – resulting in some of the craziest attack moves ever!'),
    (9, 6, 'Kid Buu Saga', 'Trapped in Forever', 'The battle between Gotenks and Majin Buu rages on inside the Hyperbolic Time Chamber. On the outside, family and friends wait anxiously for Gotenks and Piccolo to reappear. Can they successfully defeat Majin Buu and make it out alive?'),
    (9, 7, 'Kid Buu Saga', 'Feeding Frenzy', 'Powered by his insatiable hunger, Majin Buu escapes the Hyperbolic Time Chamber, leaving Piccolo and Gotenks trapped inside. Krillin and the gang are forced to fight the monster on their own. Will Buu finally make a meal out of the good guys?'),
    (9, 8, 'Kid Buu Saga', 'Gotenks is Awesome', 'Super Saiyan 3 Gotenks continues his fight with Majin Buu, and the Lookout is caught in the crossfire! As Gotenks turns up the power, so does Majin Buu – and by the time it’s over, one of them will be in way over his head!'),
    (9, 9, 'Kid Buu Saga', 'Unlucky Break', 'Gohan continues his training on the World of the Kais. Meanwhile, Gotenks briefly takes the upper hand in the battle with Majin Buu before his techniques begin to fall apart. Will Gohan be ready in time to step in and finish the fight?'),
    (9, 10, 'Kid Buu Saga', 'A Whole New Gohan', 'When Gotenks’ fusion unravels, it appears the end has finally come for Goten and Trunks. But just as things seem their worst, Gohan descends on the scene with his newly awakened powers! Finally, the tables are turning on Majin Buu!'),
    (9, 11, 'Kid Buu Saga', 'Search for Survivors', 'After being dominated on the battlefield, Majin Buu blows himself up in a desperate attempt to destroy Gohan! But is this just a ploy? Gohan seems to think so! Is Majin Buu plotting an ambush or simply trying to buy a little time?'),
    (9, 12, 'Kid Buu Saga', 'Majin Buu Transforms', 'Majin Buu reappears, ready for battle, but rather than continue his fight against Gohan, Buu stages a clever deception to absorb Gotenks and Piccolo. With the wisdom of Piccolo and the power of Super Saiyan Gotenks, Buu transforms into “Super Buu!”'),
    (9, 13, 'Kid Buu Saga', "The Old Kai's Weapon", 'After absorbing Piccolo and Gotenks, Majin Buu’s powers have increased exponentially! Armed with some new tricks, Majin Buu is poised for global destruction. Now that Gohan is alone and weakening, is there anyone who can stop the monster?'),
    (9, 14, 'Kid Buu Saga', 'Ready to Fuse?', 'Goku watches helplessly from Other World as Majin Buu sets his sights on Gohan. Luckily the Old Kai reveals a secret source of power that could save the day. Is Goku ready to bond with his son and put an end to Majin Buu’s reign of terror?'),
    (9, 15, 'Kid Buu Saga', 'Union of Rivals', 'After Majin Buu absorbs Gohan, Goku’s plan to join forces with his son is ruined. But an unlikely ally arrives on the scene – Vegeta! Will the Saiyan Prince put aside his differences and agree to merge with Goku?'),
    (9, 16, 'Kid Buu Saga', 'Meet Vegito', 'The bodies of Goku and Vegeta join to form a new Saiyan warrior. The monster Majin Buu is impressed by the strength of his new opponent, but refuses to take him seriously. Will Majin Buu’s arrogance be his undoing?'),
    (9, 17, 'Kid Buu Saga', 'Rip in the Universe', 'The newly-formed Saiyan warrior Super Vegito matches Majin Buu punch for punch. But the monster’s new opponent stirs up an uncontrollable anger within the very heart of the beast. Will Majin Buu’s frenzy mean the end of planet Earth?'),
    (9, 18, 'Kid Buu Saga', 'Vegito...Downsized', 'The battle rages on between Vegito and Majin Buu! The Super Saiyan Combo seems to have the fight well in hand. But is Vegito tempting fate by toying with Buu? What terrible tricks does the wily, pink monster still have up his sleeve?'),
    (9, 19, 'Kid Buu Saga', 'The Incredible Fighting Candy', 'Having been reduced to a coffee-flavored candy, it seems nothing can stop Vegito from being consumed by the evil Majin Buu. But when the gumdrop fights back, Buu realizes that the battle is far from over!'),
    (9, 20, 'Kid Buu Saga', 'The Innards of Buu', 'When Majin Buu absorbs Vegito, the fused Saiyan separates into Goku and Vegeta once again. Deep within the villain, they reveal their plan to rescue Gohan and the others. Can the duo survive the digestive process and carry out their mission?'),
    (9, 21, 'Kid Buu Saga', 'Mind Trap', 'Dangers abound as Goku and Vegeta continue their search for Gohan and inside of Majin Buu’s body! After meeting some disgusting bedfellows, they finally find what they’re looking for as they enter Majin Buu’s head!'),
    (9, 22, 'Kid Buu Saga', 'Deadly Vision', 'Goku and Vegeta reunite the others only to be attacked by Majin Buu! The showdown proves that fighting Buu inside his own head is a mind-bending experience. Can Goku and Vegeta survive in this twisted house of horrors where all is Buu?'),
    (9, 23, 'Kid Buu Saga', 'Evil Kid Buu!', 'When Super Buu’s body begins to mutate once again, Goku and Vegeta have to get out fast! But what awaits them should they manage to escape? What will the insidious Buu turn into next?'),
    (9, 24, 'Kid Buu Saga', 'End of Earth', "After the cords of attachment to the roly-poly Buu are cut by Vegeta, Majin Buu should mutate into a much weaker form. But instead he gets even stronger! This baffles everyone but Kibito Kai, who discloses Majin Buu's bizarre history!"),
    (9, 25, 'Kid Buu Saga', 'True Saiyans Fight Alone', "With Earth erased from existence, Majin Buu begins his search for Goku and Vegeta, leaving entire worlds destroyed in his wake. But when Buu's hunt leads him to the World of the Kais, Goku and Vegeta draw the line!"),
    (9, 26, 'Kid Buu Saga', 'Battle for the Universe Begins', 'With Majin Buu ready for a fight, Kibito Kai is stunned to see Goku and Vegeta playing a game of Rock, Paper, Scissors! Rather than use the Fusion Technique to join their powers, the duo has decided to fight Buu one at a time!'),
    (9, 27, 'Kid Buu Saga', "Vegeta's Respect", 'When Super Saiyan 3 Goku collapses from exhaustion, Vegeta enters the fight, but he doesn’t last long! Just as Majin Buu is about to deliver the deathblow, Goku makes a comeback!'),
    (9, 28, 'Kid Buu Saga', 'Minute of Desperation', "Goku's powers are fading, and he must end the battle before it's too late! Enter Vegeta, who begins a furious battle with Buu to buy Goku the time needed to gather energy. Outclassed by his opponent, can the Saiyan Prince survive!?"),
    (9, 29, 'Kid Buu Saga', 'Old Buu Emerges', 'When Vegeta falls, Mr. Satan steps in to take up the challenge! It appears the wannabe hero has signed his death warrant, but when Buu attempts to attack, the monster is crippled by agony!'),
    (9, 30, 'Kid Buu Saga', 'Earth Reborn', "As good Majin Buu wages an all-out war against his evil counterpart, Vegeta asks Dende to summon the Dragon on the new Planet Namek. With the good Buu's power dwindling, will Vegeta have enough time to carry out the final phase of his plan?"),
    (9, 31, 'Kid Buu Saga', 'Call to Action', 'Goku awaits the arrival of the Earthlings’ collective energy to vitalize the Spirit Bomb, but the energy isn’t coming! Have the people of the Earth turned a deaf ear to Vegeta’s plea for help at this most critical hour?'),
    (9, 32, 'Kid Buu Saga', 'People of Earth Unite', 'The foolish Earthlings ignore Goku, but when Mr. Satan asks for help, the humans have a change of heart. Will their outpouring of energy arrive in time? Goku can only wait and watch as Vegeta crumbles under the might of Majin Buu!'),
    (9, 33, 'Kid Buu Saga', 'Spirit Bomb Triumphant', 'After the good Buu and Mr. Satan free Vegeta, Goku launches the Spirit Bomb! Unfortunately, the weary Saiyan doesn’t have enough power to deliver the blast, and Buu sends it right back at him! Will Goku be destroyed by his own attack?'),
    (9, 34, 'Kid Buu Saga', 'Celebrations with Majin Buu', 'When Goku and his companions return to Earth after defeating Majin Buu, they are welcomed with open arms. But nobody is happy to see the good Buu! Can Mr. Satan’s pink pal manage to fit into society? Or is he destined to become an outcast?'),
    (9, 35, 'Kid Buu Saga', "He's Always Late", 'Goku has his hands full guarding four dragon eggs from the dangers of the wild, but even if he can save the baby dragons, he will soon face an even more dangerous peril: an angry Chi Chi!'),
    (9, 36, 'Kid Buu Saga', 'Granddaughter Pan', 'It’s been ten years since the demise of evil Majin Buu, and Earth is once again at peace. Gohan is a scholar. Trunks and Goten are strong, young teenagers! Vegeta and Bulma have a new daughter! And Goku is a grandfather!'),
    (9, 37, 'Kid Buu Saga', "Buu's Reincarnation", 'A new World Tournament is set to begin! With help from Majin Buu, Goku rigs the drawing so he faces a mysterious fighter in the first round of the finals! Is this timid, little village boy called Uub really as strong as Goku thinks?'),
    (9, 38, 'Kid Buu Saga', "Goku's Next Journey", 'Uub grows stronger as the battle rages, soon becoming the Saiyan’s equal, but before the match is decided, Goku makes a startling revelation! With his plan revealed, Goku and Uub depart the arena, leaving a stunned crowd in their wake.'),
]

# Dragon Ball specials (TMDB Specials): feed film keyword -> (canonical title, TMDB synopsis). Ordered: specific first.
DBZ_SPECIALS = [
    ('episode of bardock', 'Dragon Ball: Episode of Bardock (2011)', "The continuing adventures of Goku's father Bardock, who traveled through time and met new friends and enemies."),
    ('bardock', 'Dragon Ball Z: Bardock - The Father of Goku (1990)', 'The tale of Bardock, the father of Goku, and his rebellion against his master the mighty Frieza.'),
    ('summer vacation', 'Dragon Ball Z: Summer Vacation Special (1992)', 'In the streets of West City, Goku and Gohan, wearing sharp tuxedos, discuss the first three movies of Dragon Ball and the first seven of Dragon Ball Z.'),
    ('atsumare', 'Dragon Ball Z: Atsumare! Gokū Wārudo (1992)', 'Goku and his friends pose questions for the viewers about the Dragon Ball series.'),
    ('goku world', 'Dragon Ball Z: Atsumare! Gokū Wārudo (1992)', 'Goku and his friends pose questions for the viewers about the Dragon Ball series.'),
    ('history of trunks', 'Dragon Ball Z: The History of Trunks (1993)', "It has been thirteen years since the Androids began their killing rampage and Son Gohan is the only person fighting back. He takes Bulma's son Trunks as a student and even gives his own life to save Trunks's. Now Trunks must figure out a way to change this apocalyptic future."),
    ('eradicate the super saiyan', 'Dragon Ball: Plan to Eradicate the Super Saiyans (2010)', 'Dr. Raichi is one of the only survivors of the Tuffles, a race that once lived on Planet Plant before the coming of the Saiyans. The Saiyans not only massacred the entire Tuffle race, but also stole their technology and conquered the planet, renaming it Planet Vegeta in honor of their king. Raichi managed to escape with a capsule and found refuge on the Dark Planet, a world at the end of the universe. His only wish is to eradicate the last remaining Saiyans.'),
    ('eradicate the saiyan', 'Dragon Ball Z Side Story: Plan to Eradicate the Saiyans (1993)', "Dr. Raichi, a survivor of the Tuffle race that was eliminated from Planet Vegeta by the Saiyans, is trying to take revenge on the surviving Saiyans by killing them and Earth's population. Goku, Gohan, Piccolo, Trunks, and Vegeta must find and destroy generators emitting deadly Destron Gas before all life on Earth is extinguished, then find Raichi and stop him."),
    ('year-end', 'Looking Back at It All: The Dragon Ball Z Year-End Show! (1993)', 'Gohan and Goten are having a hot bath outside in the middle of winter. A dead Goku suddenly appears in front of his sons with the help of his Instant Transmission. The three Saiyans reflect back on the events that occurred during the Cell Games.'),
    ('looking back', 'Looking Back at It All: The Dragon Ball Z Year-End Show! (1993)', 'Gohan and Goten are having a hot bath outside in the middle of winter. A dead Goku suddenly appears in front of his sons with the help of his Instant Transmission. The three Saiyans reflect back on the events that occurred during the Cell Games.'),
    ('friends return', 'Dragon Ball: Yo! Son Goku and His Friends Return!! (2008)', "Goku and his family and friends encounter Vegeta's brother, and a threat from Vegeta's past shows up and causes trouble."),
    ('tree of might', 'Dragon Ball Z: The Tree of Might (1990)', None),
]

def _joint_nums(se):
    """House rule for joint slots: 1 ep -> (None, None); consecutive eps in one season (2 or more)
    -> range "S07 E37-38" (ep_end); anything else (gaps, two seasons) -> joint list "S07 E14+E16"."""
    if len(se) < 2:
        return None, None
    eps = [e for _, e in se]
    if len({s for s, _ in se}) == 1 and eps == list(range(eps[0], eps[0] + len(eps))):
        return se[-1][1], None
    return None, [list(x) for x in se]

# ── Gunsmith Cats (1995-96 OVA, 3 episodes; IMDb list, typos tidied) ─────────
DUCKTALES = {  # DuckTales (1987), IMDb list keyed on the feed's (season, episode): (name, synopsis)
    (1, 1): ("Treasure of the Golden Suns: Don't Give Up the Ship", "Part 1 of 5. Scrooge McDuck is forced to take in his three nephews Huey, Dewey, and Louie, when their Uncle Donald enlists in the Navy. As they learn to get along, the mysterious El Capitan hires the Beagle Boys to steal a small wooden ship from Scrooge's museum, saying it is a map to a real treasure ship."),
    (1, 2): ('Treasure of the Golden Suns: Wronguay in Ronguay', "Part 2 of 5. Having learned about the ship of gold, Scrooge and the triplets follow the map to South America, in a race with El Capitan, this time aided by Scrooge's archenemy, Flintheart Glomgold. Both parties are caught in the region's legendary Monsopies rainstorms."),
    (1, 3): ('Treasure of the Golden Suns: Three Ducks of the Condor', 'Part 3 of 5. An expert examines a coin from the sunken ship and declares it is from the legendary Valley of the Golden Suns. Scrooge flies to the Andes mountains to find the owner of a twin coin, and one half of the map leading to the Valley. He is aided by his nephew Donald, on temporary leave from the Navy, and pilot Launchpad McQuack.'),
    (1, 4): ('Treasure of the Golden Suns: Cold Duck', "After Scrooge goes off alone to follow the ocean currents to find the other half of the map, Launchpad and the boys follow his trail to Anarctica, where they are captured by a city of intelligent Penguins. they receive unexpected help from the boys' new governess, Mrs. Beakley, and her granddaughter Webbigail."),
    (1, 5): ('Treasure of the Golden Suns: Too Much of a Gold Thing', "Having completed the map, McDuck and Co. finally fly to the Valley of the Golden Suns. From outside they are stalked by El Capitan; from inside they are threatened by Scrooge's increasing greed, which leads him to recklessly risk all their lives against the Valley's booby traps."),
    (1, 6): ('Armstrong', "Gyro Gearloose builds a robot that can do anything efficiently and effectively. Then it goes berserk and takes over Scrooge's empire."),
    (1, 7): ("Luck o' the Ducks", 'Webigail befriends a leprechaun cast out by his people. Scrooge inadvertently saves the little man\'s life, and, knowing that his people have to grant him a wish, demands that he be given their legendary "Golden Caverns" in return. When the little people scheme to punish Scrooge for his greed, Webigail and her friend must save him.'),
    (1, 8): ('Where No Duck Has Gone Before', "Uncle Scrooge forecloses on a loan for a movie studio. To improve it, he instructs Gyro to make the set for a space show, as real as possible. When he does, Huey, Dewey, and Louie go to space with their hero 'Major Courage,' where they are captured by aliens. How will they defeat the aliens and return home? Does 'Major Courage' have 'what it takes' when it is not an act?"),
    (1, 9): ('Nothing to Fear', 'On a day when the McDuck family is trapped indoors by a thunderstorm, Magica DeSpell causes each of them to see living versions of their worst fears.'),
    (1, 10): ('Duck in the Iron Mask', 'Scrooge visits his old friend, Count Roy, of the mountain kingdom of Montedumas, only to find that his evil twin brother Ray has usurped the throne, and thrown Roy in jail wearing an iron mask.'),
    (1, 11): ('Much Ado About Scrooge', 'Scrooge and his nephews follow a trail to a remote island to find a lost play written by legendary playwright Drakespeare, followed by super-salesman Filler Brushbill.'),
    (1, 12): ('Spies in Their Eyes', 'Donald is hypnotized into stealing the control module for a prototype attack submarine Scrooge has developed for the Navy.'),
    (1, 13): ('Dime Enough for Luck', "Magica DeSpell enchants Scrooge's nephew Gladstone Gander into using his supernatural luck to infiltrate Scrooge's money bin and steal his Number One Dime, thus cursing himself with bad luck."),
    (1, 14): ('Jungle Duck', "A search for a lost silver statue causes Scrooge and the others to discover a jungle duck. Much to Mrs Beakley's surprise, the jungle duck is a Prince whom she was once a nanny to long ago."),
    (1, 15): ('Scroogerello', 'Scrooge is the servant boy for his evil stepbrothers and evil stepfather. His fairy godmother prepares him for the ball, where he falls in love with the princess. She is kidnapped! How will he rescue the princess before midnight?'),
    (1, 16): ('Top Duck', "Launchpad is terrified of making a fool of himself in front of his flying-ace family when all the McQuacks are to appear at an air show together. Launchpad is to fly Scrooge's experimental fighter plane, the Mc-X. But when the Beagle Boys sabotage his practice efforts and put themselves forward as its test pilots, the entire McQuack clan must bond together to stop an aerial assault on Scrooge's money bin."),
    (1, 17): ('Bermuda Triangle Tangle', "After a cargo ship is lost in the Bermuda Triangle, Scrooge and his nephews travel there to discover the Triangle's secret and find the missing crew."),
    (1, 18): ('The Status Seekers', 'Scrooge realizes that he is not acting like a rich snob, which makes him unpopular among other rich people. He tries to raise his social status by acting rich, but the price of this turns out to be too high for him.'),
    (1, 19): ('Sweet Duck of Youth', 'Thinking that he has become too old, Scrooge sets out to find the Fountain of Youth.'),
    (1, 20): ("Magica's Shadow War", "Magica De Spell's plan to magically use her shadow to retrieve Scrooge's number one dime backfires when her shadow overpowers her."),
    (1, 21): ("Launchpad's First Crash", 'After Launchpad crashes for a hundredth time, he and Scrooge remember how they first met (and crashed).'),
    (1, 22): ('Home Sweet Homer', 'In ancient Greece, evil sorceress Circe accidentally brings uncle Scrooge and the boys back in time, where they help a young king, Homer, to defeat her. Inspired by the ancient Greek epic poem The Odyssey.'),
    (1, 23): ('Duck to the Future', 'Magica DeSpell tricks uncle Scrooge and sends him 40 years into the future, in which she is in control. Scrooge must defeat her and return to his own time.'),
    (1, 24): ('Down and Out in Duckburg', 'Uncle Scrooge is challenged by someone collecting an old guarantee. Who will help Scrooge after the way he treated them? How will he reclaim his former wealth?'),
    (1, 25): ('Dr. Jekyll & Mr. McDuck', 'Uncle Scrooge uses a strange perfume he bought in an auction, which makes him go crazy. His nephews must find an antidote with the help of a famous British detective.'),
    (1, 26): ('Time Teasers', 'Gyro invents a time-stopping device, which gets stolen by the Beagle boys. The chase after the thieves brings Scrooge, his nephews, and Gyro centuries into the past, where they are all caught by pirates.'),
    (1, 27): ('Catch as Cash Can: Part 1 - A Drain on the Economy', "Flintheart Glomgold hires the Beagle boys to steal Scrooge's fortune, so that Glomgold could win the title of the richest duck in the world, and an amazing prize that comes with it."),
    (1, 28): ('Catch as Cash Can: Part 2 - A Whale of a Bad Time', 'Glomgold tries again to stop Scrooge from being declared the richest duck in the world, this time using a stolen submarine.'),
    (1, 29): ('Catch as Cash Can: Part 3 - Aqua Ducks', 'Scrooge must go to the bottom of the sea to recover his fortune, which was sunk in the previous episode.'),
    (1, 30): ('Catch as Cash Can: Part 4 - Working for Scales', 'After recovering his money from the bottom of the sea, Scrooge has very little time left to deliver it to Macaroon and be declared the richest duck in the world. Glomgold and the Beagle boys will stop at nothing to prevent this.'),
    (1, 31): ('Merit-Time Adventure', "A sea monster is attacking ships, and even abducts uncle Scrooge. It's up to the junior woodchucks to stop the monster, but only one of them knows how."),
    (1, 32): ('Ducky Horror Picture Show', 'Werewolf, Dracula, and other monsters come to Duckburg for an annual convention, wreaking havoc on the town and on Scrooge McDuck.'),
    (1, 33): ('The Golden Fleecing', 'Scrooge, his nephews and Launchpad must fight their way through harpies and a dragon to steal the legendary Golden Fleecing.'),
    (1, 34): ('Horse Scents', 'Flintheart Glomgold bets against Scrooge McDuck on horse racing, in a hope of becoming the richest duck in the world, and he is willing to use any means to ensure his victory.'),
    (1, 35): ("Duckworth's Revolt", 'After Duckworth is fired so he can find his own fortune, he and the nephews are captured and enslaved. How will they get back to Earth?'),
    (1, 36): ('Ducks of the West', "Scrooge's oil reserves are suddenly dried up. He goes to the land of the cowboys to find out why."),
    (1, 37): ('Pearl of Wisdom', 'A couple of thieves steal a huge pearl from Banana Island inhabitants and sell it to Scrooge. But the pearl turns out to be far more valuable than they thought.'),
    (1, 38): ('Once Upon a Dime', 'Uncle Scrooge tells the story of how he made his fortune.'),
    (1, 39): ('Dinosaur Ducks', "Scrooge and Launchpad go to the Lost World to get a dinosaur for Scrooge's zoo."),
    (1, 40): ('Sphinx for the Memories', 'Donald is mistaken for an Ancient Egyptian ruler, known as the Garbled One, whose spirit later takes over his body.'),
    (1, 41): ('Double-O-Duck', 'When a spy who looks exactly like Launchpad is caught, Launchpad is offered to impersonate that spy in order to foil an evil plot.'),
    (1, 42): ('Micro Ducks from Outer Space', 'Tiny aliens visit Earth and leave one of their machines behind. When Scrooge tries to use this machine, he creates a very small problem.'),
    (1, 43): ('Robot Robbers', 'Gyro creates giant robots for construction work, but Beagle Boys find another use for them.'),
    (1, 44): ('Send in the Clones', "Magica De Spell transforms the Beagle Boys into Scrooge's nephews and sends them to retrieve Scrooge's Number One Dime."),
    (1, 45): ('Lost Crown of Genghis Khan', 'Scrooge and his nephews must beat other treasure hunters and recover the lost crown of Genghis Khan from the Abominable Snowman.'),
    (1, 46): ('The Right Duck', "Thanks to Launchpad's stupidity, he and Dufus find themselves in a rocket heading for Mars. How will they get back?"),
    (1, 47): ('Back Out in the Outback', "Someone of something is attacking the sheep on the Scrooge's farm in Australia. He goes down there to investigate."),
    (1, 48): ('Sir Gyro de Gearloose', 'Fed up with just being considered a "Gadget Man," Gyro uses his time-tub to go back to medieval times to become a brave knight. However, his penchant for invention soon gets the better of him.'),
    (1, 49): ('Raiders of the Lost Harp', 'Scrooge discovers the Lost City of Troy, in which he finds a magic harp. But his claim on the harp is challenged by Magica DeSpell and the Minotaur.'),
    (1, 50): ('All Ducks on Deck', 'A strange creature who calls himself Phantom Blot steals a top secret jet in order to conquer the world. Scrooge, his nephews, and Launchpad team up with Donald to stop this evil plot.'),
    (1, 51): ('The Curse of Castle McDuck', 'Scrooge McDuck takes his nephews and Webby back to Scotland, visiting both Cottage McDuck, and Castle McDuck. However, the locals are fearful of the castle, claiming a supernatural hound haunts the grounds.'),
    (1, 52): ('Superdoo!', 'Dufus finds an alien crystal, which gives him superpowers.'),
    (1, 53): ('Earth Quack', 'Strange underground creatures settle under Duckburg and cause earthquakes for fun. Scrooge and his nephews go down to stop them.'),
    (1, 54): ("Magica's Magic Mirror / Take Me Out of the Ballgame", "Magica DeSpell tricks Scrooge with a magic mirror to get his lucky dime. / Duckworth becomes a baseball coach, even though he doesn't know a first thing about baseball."),
    (1, 55): ("Scrooge's Pet", 'Webbie has an idea to help Uncle Scrooge worry less about his money. However the pet causes more worry when it takes the new combination for the safe door.'),
    (1, 56): ('The Money Vanishes', "The Beagle Boys steal Gyro's teleportation device to get to the Scrooge's gold."),
    (1, 57): ('Back to the Klondike', 'Scrooge returns to the place where he started making his fortune, but finds more of his past than he expected.'),
    (1, 58): ('Master of the Djinni', 'McDuck and Glomgold race each other to find the magic lamp of Aladdin, but finding the lamp turns out to be just the beginning.'),
    (1, 59): ("Launchpad's Civil War", 'Launchpad is invited to participate in a reenactment of a civil war battle. He feels honored at first, but the honor turns out to be more of an insult.'),
    (1, 60): ('Hero for Hire', "After being fired by Scrooge, Launchpad is recruited as a movie hero, not realizing that he's being used by the Beagle Boys to rob Duckburg's banks."),
    (1, 61): ('Maid of the Myth', 'A group of vikings, who were cut off from civilization for centuries, attack Duckburg and abduct Mrs. Beakley. Scrooge and his team are off to the rescue.'),
    (1, 62): ('Hotel Strangeduck', 'Scrooge buys an old castle and tries to turn it into a hotel, but the castle appears to be haunted. Or is it?'),
    (1, 63): ('Duckman of Aquatraz', 'Scrooge is framed for the robbery of a famous painting and is sent to Aquatraz prison.'),
    (1, 64): ('The Uncrashable Hindentanic', 'Flintheart Glomgold gives Scrooge the challenge of turning a profit on the retired airship, the Hindentanic. However, when it looks like Scrooge may best him again, Glomgold prepares to sabotage the star-studded maiden voyage.'),
    (1, 65): ("'Till Nephews Do Us Part", "Scrooge's plans to merge McDuck Enterprises with Vanderbucks Industries soon includes a proposal of marriage when he falls for CEO Millionaira Vanderbucks."),
    (2, 1): ('Time Is Money: Part 1 - Marking Time', 'Glomgold sells a useless island to Scrooge, but upon learning that the island is rich in diamonds, he gets it back by trickery. Scrooge decides to travel back in time to prevent this from happening, but ends up in the distant past.'),
    (2, 2): ('Time Is Money: Part 2 - The Duck Who Would Be King', 'Scrooge tries to return to the present, after being stranded in prehistoric times. On the way he discovers stowaways – a cave duck named Bubba and his pet triceratops Tutsi.'),
    (2, 3): ('Time Is Money: Part 3 - Bubba Trubba', 'After returning to the present, Scrooge get his hands on the diamond mine, stolen from him by Glomgold in the previous episodes. Meanwhile, Bubba tries to get used to living in the modern world.'),
    (2, 4): ('Time Is Money: Part 4 - Ducks on the Lam', "Scrooge still has to pay 10 million to Glomgold for the diamond island. Glomgold will stop at nothing to sabotage Scrooge's attempts to pay him."),
    (2, 5): ("Time Is Money: Part 5 - Ali Bubba's Cave", 'Scrooge has one last chance to pay Glomgold and get the diamond island, but he is running out of time.'),
    (2, 6): ('Super DuckTales: Part 1 - Liquid Assets', "Scrooge hires accountant Fenton Crackshell to keep track of his fortune. When Fenton hears Scrooge wants his assets kept 'liquid,' he ends up dumping the entire fortune in Lake Dobegone, where the Beagle Boys soon find it."),
    (2, 7): ('Super DuckTales: Part 2 - Frozen Assets', 'After recovering his fortune, Scrooge asks Gyro Gearloose to build a security robot, which ends up keeping even Scrooge away from his fortune.'),
    (2, 8): ('Super DuckTales: Part 3 - Full Metal Duck', 'Gyro creates a wearable suit dubbed "Gizmoduck," which accidentally finds it\'s way into Fenton Crackshell\'s hands. However, Fenton soon uses the suit to become Duckburg\'s newest hero, much to the chagrin of the Beagle Boys.'),
    (2, 9): ('Super DuckTales: Part 4 - The Billionaire Beagle Boys Club', "The Beagle Boys manage to take control of Gizmoduck, and use him to make off with Scrooge's fortune."),
    (2, 10): ('Super DuckTales: Part 5 - Money to Burn', 'Scrooge tries to rescue his money bin from under the sea, but before he can get to it, the bin is taken away by alien robots.'),
    (3, 1): ('The Land of Trala La', 'Scrooge has a nervous breakdown from all the money problems, so he sets out to find a mythical Land of Trala La, where there is no money. But running away from money is not as simple as it sounds.'),
    (3, 2): ('Allowance Day', "Huey, Dewey and Louie's plan to make Scrooge think it's Saturday to get their allowances causes a global crisis."),
    (3, 3): ('Bubbeo & Juliet', 'Bubba falls in love with a girl next door. Unfortunately for both of them, their parents are engaged in a petty war with each other.'),
    (3, 4): ('The Good Muddahs', 'The Beagle Babes kidnap Webby for ransom, but then decide to keep her.'),
    (3, 5): ('My Mother the Psychic', "Fenton's mother is zapped by a TV set and gets the ability to predict the future, which quickly becomes a burden."),
    (3, 6): ('Metal Attraction', 'Gyro builds a robot maid and gives her emotions so she could do her job better. But things get out of control when the robot falls in love with Gizmoduck.'),
    (3, 7): ('Dough Ray Me', 'Gyro invents a device, which can duplicate any object. But the duplication process has an unexpected side effect, which puts Duckburg in serious jeopardy.'),
    (3, 8): ("Bubba's Big Brainstorm", "Tired of being dumb, Bubba uses Gyro's Thinking Hat to become smarter, only to discover that he has more value as a prehistoric goon."),
    (3, 9): ('The Big Flub', "Fenton uses one of Gyro's half-baked inventions, a levitating bubblegum, to make a fortune, but the success doesn't last."),
    (3, 10): ('A Case of Mistaken Secret Identity', "Fenton longs for the recognition of his heroic deeds as Gizmoduck. The situation really goes out of hand when people come to believe that Gizmoduck's secret identity is Launchpad."),
    (3, 11): ('Blue Collar Scrooge', 'Scrooge gets amnesia and ends up working at one of his own factories in terrible conditions. Eventually, this makes him realize the error of his ways, and become a more generous employer – well, at least a little bit.'),
    (3, 12): ('Beaglemania', "When trying to steal the prize money for a Rock and Roll contest, the Beagle Boys sing a song titled 'The Boogie Beagle Blues,' and end up impressing the crowd and winning the prize money! They soon become a music sensation."),
    (3, 13): ('Yuppy Ducks', 'After Scrooge is quarantined, his nephews take over the business with disastrous results.'),
    (3, 14): ('The Bride Wore Stripes', "Ma Beagle pretends to be Scrooge's wife to get half of his money."),
    (3, 15): ('The Unbreakable Bin', 'Gyro invents an unbreakable glass, which Scrooge uses to protect his money bin. But the glass has one weakness, and Magica DeSpell finds out about it.'),
    (3, 16): ('Attack of the Fifty-Foot Webby', 'Webby turns into a giant, after discovering a magic spring during an expedition to the jungle.'),
    (3, 17): ('The Masked Mallard', 'To improve his public image, Scrooge becomes a superhero. But that gets him in even more trouble.'),
    (3, 18): ('A DuckTales Valentine (Amour or Less)', "Scrooge steals Cupid's arrows from an ancient temple, which attracts the attention of the Greek gods. Things get even more complicated when Scrooge himself falls under the arrows' spell."),
    (4, 1): ('Ducky Mountain High', 'McDuck and Glomgold are trying to cheat each other out of getting a newly discovered gold deposit. But they may not be the best cheaters in the game anymore.'),
    (4, 2): ('Attack of the Metal Mites', "Glomgold's scientists create mites that eat metal. Glomgold tries to use them to ruin Scrooge."),
    (4, 3): ('The Duck Who Knew Too Much', 'While being on an unauthorized vacation, Fenton must stop spies who intend to rob Scrooge, but he has to avoid being seen by Scrooge at the same time.'),
    (4, 4): ('New Gizmo-Kids on the Block', "Fenton's mother accidentally shrinks the Gizmo-suit in a wash, which creates an opportunity for Huey, Dewey, or Louie to become the newest Duckburg's superhero. But which one of them will succeed?"),
    (4, 5): ("Scrooge's Last Adventure", "Scrooge and Fenton embark on a most dangerous quest inside a computer to save Scrooge's fortune from a computer glitch."),
    (4, 6): ('The Golden Goose: Part 1', "The mystical Golden Goose, which can turn anything to gold, accidentally falls into Scrooge's hands. Blinded by greed, Scrooge puts the entire world at risk."),
    (4, 7): ('The Golden Goose: Part 2', 'The Golden Goose goes out of control and threatens to turn the entire world into gold. Scrooge and his team have only one chance of stopping it.'),
}

CHARLIE_BROWN_SNOOPY = {  # The Charlie Brown and Snoopy Show (1983), IMDb, keyed on the feed's (season, episode)
    (1, 1): ("Snoopy's Cat Fight", "Charlie Brown can't pitch, Sally's struggles in school, Charlie Brown and Peppermint Patty share a desk, Lucy finds new ways to annoy Schroeder. Lastly Snoopy, Linus, and Woodstock fight the cat next door for Linus' blanket."),
    (1, 2): ('Snoopy: Team Manager', "Lucy's garden, Re-Run's life, Linus loses his blanket, and Snoopy manages the baseball team."),
    (1, 3): ('Linus and Lucy', "Sally gets Snoopy's help with a school assignment, the gang plays football and plays in the snow, Lucy fawns over Schroeder, Charlie has a kite flying fiasco, and the various ways Lucy tortures Linus."),
    (1, 4): ('Lucy vs. the World', "Lucy has to put up with a lot; but she can also dish it out with the best of them whether it's playing baseball, or putting up with her brother. Other stories include Peppermint Patty staying at Charlie Brown's house and Snoopy is nominated for an award."),
    (1, 5): ("Linus' Security Blanket", 'Episode shorts include "Snoopy & Woodstock," "Sally," "Piano," "Baseball," "Sunset," "Football," "Security Blanket," "Kite," "Woodstock," and "Clinging Snoopy."'),
    (1, 6): ("Snoopy: Man's Best Friend", 'Snoopy is a complex dog. Various stories include his amorous side, his playful side, his role as a protector, a watchdog, and even a rescue dog.'),
    (1, 7): ('Snoopy the Psychiatrist', "Lucy picks on Charlie Brown driving him to seek help from Snoopy. Charlie Brown and Linus try to fly a kite. Peppermint Patty and Snoopy go to a dance. Thiebault borrows Charlie Brown's baseball mitt and then insults Peppermint Patty and Marcie."),
    (1, 8): ("You Can't Win, Charlie Brown", 'Short stories include Charlie Brown and Snoopy discussing puppy training, Rerun contributing to the baseball team, Lucy and Linus playing in the snow, and Peppermint Patty and Marcie in school among many others.'),
    (1, 9): ('The Lost Ballpark', "Charlie Brown walks funny, Marcie finds her mean streak after a boy develops a crush on her, Linus and Snoopy go truffle hunting, and Charlie Brown's team suffers setback after setback."),
    (1, 10): ("Snoopy's Football Career", "Peppermint Patty is accused of stealing her teacher's gold stars and she enlists Snoopy's help in order to clear her name. Linus claims someone stole his blanket; the search leads to a likely culprit. Schroeder's piano playing elicits many varied reactions. The gang tries to teach each other how to play football leading to hilarious moments."),
    (1, 11): ('Chaos in the Classroom', "Sally's interesting theories about schooling and her trouble with a kid whose ruler she borrowed. The kids play football leading to Lucy pulling the football away from Charlie Brown. Marcie and Peppermint Patty become school crossing guards. Linus' blanket has a mind of its own and begins to annoy Lucy. Charlie Brown's team goes through the predictable struggles."),
    (1, 12): ("It's That Team Spirit, Charlie Brown", "Snoopy uses various techniques to get a hold of Linus' blanket including acting like a vulture. Peppermint Patty continues to struggle in school to the point where she threatens to drop out and hang out with Snoopy all day. Re-Run goes for a ride on his mother's bicycle. Charlie Brown tries to coach up his baseball team."),
    (1, 13): ('Lucy Loves Schroeder', "Charlie Brown tangles with the Kite-Eating Tree. Snoopy eats Sally's homework. The gang goes to summer camp where Peppermint Patty confronts the little red-haired girl. Lucy fawns over Schroeder unsuccessfully. Something that goes bump in the night scares Snoopy, so he seeks help from Lucy."),
    (2, 1): ('Snoopy and the Giant', "Snoopy breaks his foot and must wear a cast, which proves complicated when he has to play for Peppermint Patty's baseball team. Meanwhile, Woodstock grows a beanstalk to the sky, where he and Snoopy meet a cookie-hoarding giant. Finally, the youngest of the Van Pelts has to deal with various problems."),
    (2, 2): ("Snoopy's Brother Spike", "Peppermint Patty asks Charlie Brown for help with her team. Linus waits up for the Great Pumpkin while Charlie Brown and Peppermint Patty go bowling. Snoopy's older brother Spike vists."),
    (2, 3): ("Snoopy's Robot", "Snoopy drives the gang to a computer camp. Once they explore the world of computers and Snoopy plays with a robot. Linus starts a clinic for kids that have security blankets. Snoopy goes to visit Spike in the desert taking Linus' blanket with him. Charlie Brown and Peppermint Patty go on a date. Later Marcie and Peppermint Patty both develop a crush on Charlie Brown."),
    (2, 4): ("Peppermint Patty's School Days", "Peppermint Patty's struggles in school are chronicled. Snoopy develops a cool trick after his antics begin to wear on the kids' nerves. Schroeder doesn't know how to get to piano camp. The gang flys him there on Snoopy's doghouse."),
    (2, 5): ("Sally's Sweet Babboo", "Charlie Brown reflects on his most memorable Christmas while Sally and Lucy prepare for Valentine's Day and Peppermint Patty writes an award-winning essay on Snoopy."),
}
BEYBLADE = {  # Beyblade (2001) TMDB: S1 = Beyblade, S2 = V-Force, S3 = G-Revolution; feed '1x48' / '2x01'
    (1, 1): ('The Blade Raider', 'Tyson is caught up in the sport of Beyblading, but can he balance Beyblading and martial arts?'),
    (1, 2): ('Day of the Dragoon', 'When Tyson and Kai end up battling against each other, Tyson is easily defeated. Can he unlock a mythical bit beast to even the score?'),
    (1, 3): ('Take It to the Max', "Can Kenny's friendship with Tyson continue when a new kid named Max seems to be stealing Tyson away?"),
    (1, 4): ('The Qualifier Begins', 'Max and Tyson arrive at the tournament and Tyson faces his first opponent.'),
    (1, 5): ('Draciel of Approval', 'The first matchup in the semi-finals is Max vs. Kai. Can Max pull the upset off without a bitbeast giving him support?'),
    (1, 6): ('Dragoon Storm', 'The mysterious blader Ray and Tyson do battle in the second round. Can Tyson survive the mysterious Tiger Claw Attack?'),
    (1, 7): ('Thirteen Candles', "The National Beyblade Championship Match is set – with Tyson facing off against reigning champion, Kai. It's not until Grandpa throws a surprise party for Tyson that the rookie sensation realizes he has forgotten his own birthday, but what will Kai have in store for him?"),
    (1, 8): ("Bladin' In The Streets", "Tyson and his new team, the Bladebreakers, prepare for the World Championships. Kai seems to reject his newfound team and leads them on a chase through the streets. That's where the guys learn some lessons about Beyblading from some very mysterious 'bladers."),
    (1, 9): ('Showdown in Hong Kong', "Our heroes arrive in Hong Kong on a stop-over to the Asian World   Championships when they run into Ray's old gang, the White Tigers. Naturally, a Beyblade battle quickly ensues."),
    (1, 10): ('Battle in the Sky', "The Bladebreakers discover that them and the White Tigers are in different divisons. To face them, they'll have to make it to the finals, but can the Unknown Tall Boys shock everyone and defeat the Bladebreakers ending all national title hopes?"),
    (1, 11): ('Bye Bye Bit Beast', 'Kevin decides to try and destroy Ray by stealing his data. What will happen if Kevin succeeds? Will the Bladebreakers have any chance of winning the Asian tournament, or will something worse happen?'),
    (1, 12): ('Adios Bladebreakers', 'With his bitbeast gone, Ray loses all confidence and decides to leave the Bladebreakers. Can Tyson convience him to come back, or will Mariah convience him that the White Tigers team is his real home?'),
    (1, 13): ('Crouching Lion, Hidden Tiger', 'With the Bladebreakers having impressed everyone, the White Tigers decide to get serious. Can they show everyone why they are the best?'),
    (1, 14): ('The Race is On!', 'A rockslide makes Tyson and Ray fall behind on their way to the semi-final matchup. Can they make it on time, or will a forfit keep the Bladebreakers from a showdown with the White Tigers?'),
    (1, 15): ('Going for the Gold', "The Asian finals begin between Max and Gary, but Gary's open-mindedness makes everyone think he can't win a thing. Will Gary's true wrath be unleashed to show why he battles instead of Kevin?"),
    (1, 16): ('My Enemy, My Friend', 'Ray and Mariah get ready to go head to head, but can these two lovers put aside their feelings for the match. Maybe their bitbeasts will have something to say about it.'),
    (1, 17): ('A Score to Settle', "When Tyson and Lee's matchup turns out to be a draw, it's up to Ray to defeat his old team and keep Driger. How will Driger and Ray react to this news?"),
    (1, 18): ('A Star is Born', 'With the Asian Tournament over, the Bladebreakers head home for a small break, but what will happen now that Tyson feels he has power?'),
    (1, 19): ('Under the Microscope', 'Max insists on seeing his mom before the American tournament, but what will he do when he finds out she works for the opposing team?'),
    (1, 20): ('All Relative', "After their non-competition loss to Emily of the All Starz at the BBA Research Center, the Blade Breakers sneak around the high-tech facility, hoping to learn more about their competition. There, they confront two other All Starz, and Max learns more about his Mom's job at the BBA – specifically, a rumor of why Max wasn't asked to join the All Starz Team."),
    (1, 21): ('Practice Makes Perfect', 'Can the Bladebreakers gain their confidence back after seeing all the fancy American equipment?'),
    (1, 22): ('Blading with the Stars!', 'When Max participates in a charity Beyblade event, he must teach Emily what team work is all about. Can he succeed?'),
    (1, 23): ('Showdown in Vegas', 'The American tournament begins in Las Vegas. Will Kai decide to show the All Starz his true power?'),
    (1, 24): ('Viva Las Vegas', 'The Blade Breakers decide to study the All Starz moves so they can become stronger. Will they succeed?'),
    (1, 25): ('My Way or the Highway', 'When Tyson gets a stomachache before the semi-finals, Kai must step up and take his place. Can the Bladebreakers keep their momentum going in the mysterious New Jersey Turnpike?'),
    (1, 26): ('Catch a Shooting All-Star', "Tyson's health is restored before the finals, so he gets ready to battle again. Can Max help them realize he can defeat his mom's team, or will Kai get the final spot?"),
    (1, 27): ('The Battle of America', 'The finals continue. Can the Blade Breakers muster the strength to win, or will the All Starz become the new American Champions?'),
    (1, 28): ('Bottom of the Ninth', "It's Max versus Michael for the American team championship. Which team will end up being victorious?"),
    (1, 29): ('Play It Again, Dizzi!', 'Kenny ponders how the Bladebreakers got together, and he wonders what the next touranment will bring.'),
    (1, 30): ('Cruising for a Bruising', 'When the Bladebreakers run into Robert on a ship to Russia, they realize just how much their bitbeasts need to develop. Can they learn how to gain the strength needed?'),
    (1, 31): ('London Calling', "When the Bladebreakers arrive in London, a mysterious tape about evil bitbeasts is waiting for Tyson. Can they interpret what Tyson's father is trying to tell them before they encounter an evil bitbeast, or is it already to late?"),
    (1, 32): ('Darkness at the End of the Tunnel', 'The Dark Bladers try once again to steal the Bladebreakers bitbeasts and turn them evil in a subway tunnel. Will they succeed?'),
    (1, 33): ('Last Tangle in Paris', 'The Blade Breakers arrive in Paris, but the Dark Bladers follow them there. Can the Blade Breakers handle one more battle with the Dark Bladers, or will additional and unexpected help come to save them?'),
    (1, 34): ('Art Attack', 'Tyson determines to battle the blader named Oliver, but does he have any chance at victory?'),
    (1, 35): ('When in Rome... Beyblade', "The Blade Breakers arrive in Rome to battle against their next opponent, Enrique. Can Tyson finally successfully defeat one of Europe's top bladers, or will he learn that he has a lot of skills to develop?"),
    (1, 36): ('Deja Vu All Over Again', "Tyson determines that he must defeat Enrique if his reputation as a top Beyblader is to be restored, but when Oliver arrives it becomes 2 of Europe's top bladers against Tyson's ego. Can he figure out a way to show that bitbeasts should be used for more than just power?"),
    (1, 37): ('A Knight to Remember', "Enrique and Oliver take the Blade Breakers to Robert's mansion, but can Tyson get his rematch against Robert, or will this Johnny character interfer?"),
    (1, 38): ('Olympia Challenge', 'The Blade Breakers decide to challenge Robert, Johnny, Enrique, and Oliver to a team battle. They accept, but can ""The Majestics"" work together as a team when they\'ve been individual fighters their entire life?'),
    (1, 39): ('A Majestic Battle... A Majestic Victory?', "It's Kai versus Johnny and Tyson versus Robert for the right to go to the World Championships in Russia. Who will win the bout?"),
    (1, 40): ('Hot Battle in a Cold Town', 'A mysterious man named Boris invites the Bladebreakers to his physilities for a practice battle. Should they trust him, and if they do, then can they win the battle?'),
    (1, 41): ('Out of the Past', "Kai investigates Boris' Abbey since he feels some sort of draw to it. What will he find? Also, Max meets up with the All Starz and Ray meets up with the White Tigers. Why have they come to Russia?"),
    (1, 42): ('Drawn to the Darkness', 'Kai must choose whether he wants the power of Dark Dranzer or the friendship of the Blade Breakers. Which will he decide?'),
    (1, 43): ('Live and Let Kai!', "While the Bladebreakers try and find out what Kai's doing, the All Starz get ready to scrimmage the Demolition Boys, but when Kai shows up on the Demolition Boys and challenges all 4 All Starz at once, you know fire works will erupt. What will he do?"),
    (1, 44): ('Losing Kai', 'The White Tigers determine to get revenge on Kai for the All Starz, but will they need to when Tyson and the Bladebreakers decide to try and talk some sense into Kai?'),
    (1, 45): ('Breaking the Ice', "Kai decides he wants all of the bitbeast, so he challenges the Bladebreakers to a match. Will they stand a chance without Max, who's with his mom at the airport?"),
    (1, 46): ('First Strike', "Kai and Tyson's father appear to let everyone know what Biovalt is really up to. Can the Bladebreakers find a way to stop them?"),
    (1, 47): ('A Lesson for Tyson', 'The Majestics show up in Russia with a challenge for the Bladebreakers, defeat them in a match, or lose their bitbeasts. Why have they come to Russia, and why do they want the Bladebreakes bitbeasts?'),
    (1, 48): ('Victory in Defeat', 'Kai is given a tempting offer from his grandfather Voltaire, use dark Dranzer, or risk losing Dranzer forever. Will he give in?'),
    (1, 49): ('A Wicked Wind Blows', 'With Kai losing in the first round, Ray must find some way to even up the score. Can he find the strength to do so, and if he does, will he risk losing Drigger forever?'),
    (1, 50): ('New and Cyber-Improved...', "When Tala gets cyber implants and Tyson gets new blading equipment, you know their match strategy's are bound to change, but just how will the changes affect the championship?"),
    (1, 51): ('Final Showdown', 'A grave meeting is held between the Majestics, Kevin of the White Tigers, and the Dark Bladers in case Tyson should lose the match. Can Tyson survive in this other dimension, or will the Demolition Boys become World Champions and rulers?'),
    (2, 1): ('Shot Down in Flames!', 'Tyson starts the new season arrogant as always. There is a new blader in town called Mr. X. Can Tyson defeat him?'),
    (2, 2): ('The Search for Mr. X', 'Tyson is more determined than ever to face Mr. X again. Meanwhile Ray and Max are defeated by mysterious bladers as well. Is Chief to late to stop Tyson from battling Mr. X again?'),
    (2, 3): ('Unseen and Unleashed', "Chief in on his way to tell Tyson what he has learned about the three mysterious bladers. We find out Mr. X's name is Ozuma. Chief, Tyson, and Hilary are to mee to discuss tactics. When Tyson arrives to meet the other two they are gone. What happened to them?"),
    (2, 4): ('Searching for Dragoon', 'Tyson has to track down what happened to Chief and Hilary. He is led to a run down boat that transports him to a room with a glass front. Can Tyson save his two friends?'),
    (2, 5): ("Guess Who's Back in Town?", 'Chief can only assume that since Tyson, Ray, and Max have been defeated by mysterious bladers that Kai is next. Is Chief right? Meanwhile Kai is back in school and meets a guy named Wyatt.'),
    (2, 6): ('The Magtram Threat', 'Gideon, the one who is bhind the kidnapping of Chief and Hilary, has got him a new recruit by the name of Snakey. Can Snakey defeat Tyson and Dragoon?'),
    (2, 7): ('The Reunion Begins', "After reviewing Tyson and Snakey's battle Dizzi and Chief figure out Snakey was using a Magtram-enhanced Beyblade. The same metal that was used on the boat Tyson was on. Gideon has a team called Team Psykick. Can the Bladebreakers defeat Team Psykick?"),
    (2, 8): ('Return of the Bladebreakers!', 'The newly reunited Bladebreakers begin training for their upcoming battle with Team Psykick.  Armed with the new MG Core, which will give the team complete control of their blades, one question comes to mind. Can they manage to learn to use the core correctly?'),
    (2, 9): ('La Isla Bey-Nita', 'The Bladebreakers are trapped on an island. Max is the first to battle against a character named Chameleon, but what tricks does Chameleon have in store for him, and why did team Psykick drag them all the way out to an unknown island?'),
    (2, 10): ('The Island of No Return', 'Ray is next to battle a guy named Bat, who can see in the dark. Can Ray overcome not seeing in the dark to keep his bitbeast Driger?'),
    (2, 11): ('The Evil Island of Dr. B', "After Kai's win against Figel, he joins Kenny and Hilary to resume their journey to the lighthouse. From there the heroes hope to get a clear satellite signal to call for help.  Will they be able to call for help before Daryl takes on the wounded Tyson?"),
    (2, 12): ('Bring Me Dranzer', "Gideon plans to create his own Cyber Bit Beasts but lacks vital data on Dranzer. Meanwhile the Saint Shields plan their own attack on Dranzer and send Dunga to do the job. Will the Blade Breakers realize there's a conspiracy against them before it's too late?"),
    (2, 13): ('Testing One, Two, Three', "Joseph decides to find out what the Psykicks are doing with the data they've collected from their matchups with the BladeBreakers. His discoveries cause them to escalate matchups against the BladeBreakers as they secretly test Max & Ray in a two vs. two battle against Miriam & Joseph. Who will win the match-up, and just what did Joseph discover?"),
    (2, 14): ('Gideon Raises Gerry!', 'Doctor B unveils the first Cyber Bit Beast to the world. Gerry from Team Psykick is chosen to be the first to wield this new Beyblade. What can possibly go wrong with an untested, experimental, extremely powerful, Mad Scientist created Bit Beast?'),
    (2, 15): ('Show Me the Bit-Beasts!', "Kenny discovers that someone has made copies of all the Blade Breakers' Bit Beasts and the team decides to prepare themselves for battle. Hilary feels left out because she can't see the team's Bit Beasts so she joins the gang in their training."),
    (2, 16): ("Team Psykick's New Recruit", "Dr. B and his team have finally perfected the Cyber Bit Beast and are ready to test it on the BladeBreakers, but first they need to find a Blader strong enough to take on the challenge.  Will Kai's classmate Wyatt be just the Blader they're looking for?"),
    (2, 17): ("Hilary's Bey-B-Cue", "Getting fed up with the rest of the team, Tyson decides to quit. This doesn't last for long, when his insatiable appetite lures him back into the fold.  Grandpa's fishing doesn't work out according to plan either. The catch of the day has turned the tides on this old man, but who are these new bladers that save him. Can the BladeBreakers trust them?"),
    (2, 18): ('When Friends Become Foes', "The Blade Breakers sneak into Doctor B's lab, where Tyson learns that the dreaded Psykick's have recruited his new pal Kane into their ranks, but can they convience them to leave the Psykicks, or have the Cyber Bit Beast already begun taking them over?"),
    (2, 19): ('Their Own Private Battles', 'After seeing the Cyber Bit Beasts in action, Tyson vows to do whatever it takes to beat them. Ray develops an unexpected friendship with Salima of Team Psykick in the hopes of learning more about their next challenge, but is she really to be trusted, or is she planning on taking Ray down some how?'),
    (2, 20): ('The Power Half Hour!!', 'Tyson struggles to control his new ""tricked out"" Beyblade. His frustration leads him to battle Ozuma who is always around to teach Tyson a lesson when he needs one. Will Tyson finally be able to defeat Ozuma, or will Ozuma destroy Tyson\'s blade and ego for good?'),
    (2, 21): ('The Battle Tower Showdown', 'The Bladebreakers and Hilary head for their battle against Team Psykick in a helicopter. They are met in the Battle Tower by robots. Luckily the Saint Shields are there to cover their backs. Max and Jim are the first two to battle. Who will win the first round?'),
    (2, 22): ('Max Takes One for the Team', 'Jim and Cyber Draciel appear to have the upper hand due to the Cyber repair system, but can Max find a way to make defeat into victory?'),
    (2, 23): ('The Bigger the Cyber-Driger...The Harder It Falls...', "Selima and Ray battle head to head in the second match up, but will Cyber Driger prove to be too strong for Driger, or will driger's previous power fully return?"),
    (2, 24): ('Ghost in the Machine', "Kai squares off against Goki on Level Four of Gideon's Battle Tower. But when his real opponent turns out to be the ghost of his friend Wyatt, Kai finds himself helpless.  Can the Bladebreakers help Kai lay his guilt to rest or is this the Bladebreakers final defeat?"),
    (2, 25): ('Raising Kane!!', 'The final battle between Tyson and Kane begins with a shock. Kane actually decides to battle fair without the help of Cyber Dragoon, but can this resolve last long, or will Tyson and Dragoon see powers they never could have imagined?'),
    (2, 26): ('Cyber Dragoon Takes Control!', 'Tyson faces off against Kane only to discover that Kane has fallen under the control of his Cyber Bit Beast. Tyson reluctantly tells Dragoon to give up, but will Dragoon listen, or will his loyal Bit Beast summon the strength to keep fighting and inspire Tyson to do the same?'),
    (2, 27): ('Building the Perfect Bit Beast!', 'At the conclusion of the fierce battle between Tyson and Kane, the Battle Tower starts to collapse around them.  During their mad dash to make it out of the building, Max realizes that Draciel is still inside. How will he get him out of there?'),
    (2, 28): ('Hot Rock', "The Bladebreakers and Hilary head off for NYC. Max's mom Judy is their to greet them. Judy unveils a secret rock to the BladeBreakers, but when it gets stolen its up to the BladeBreakers to get it back. Can they succeed?"),
    (2, 29): ("A Friend's Cry / Bad Seed in the Big Apple", "As it turns out Max's friend Alan was part of the scheme to steal the powerful rock. Can Max manage to defeat Alan and get him to reveal what's going on?"),
    (2, 30): ('Get a Piece of the Rock!', 'The Bladebreakers return to Japan accompanied by Judy. Mr. Dickenson tells all of them about a partner he used to work with named Dr. Zagart. Tyson has to learn to control his new Beyblade Dragoon V2. The Saint Shields decide to efeat Tyson before he can learn to control his new blade, but will they succeed when a mysterious fighter appears?'),
    (2, 31): ('Attack of the Rock Bit Beast', 'The search for the missing rock  and the mysterious Dr. Zagart goes on. Unfortunately the BladeBreakers are at a loss as to where they should look. When Foxy challenges Ray to a match, the team unknowingly moves a step closer to solving the mystery, but first they have to defeat Foxy. Will they succeed?'),
    (2, 32): ('Lots of Questions... Few Answers', "After Foxy's attack, the team has many questions, but few answers. Who was behind the attack and how is the rock involved?"),
    (2, 33): ('Rock Bottom!', "When Ray loses Driger to Dunga's Vortex Ape, the Bladebreakers resolve to go back into training and rescue him. But will they be able to save Driger without putting themselves into further jeopardy? And what is Dunga's real reason for taking Ray's bit-beast?"),
    (2, 34): ('Itzy Bey-Itzy Spider', 'Tyson runs into a sticky situation while trying to figure out how to get Driger back.  Net and his Bit Beast Spider coax Tyson into releasing Dragoon so they can capture it for their own goals. Will he be able to escape from this web slinging assassin?'),
    (2, 35): ('See No Bit Beast, Hear No Bit Beast', "There's a new Blader after Kai's Bit beast and he's ready for battle. The only problem is he's quiet as the wind and as strong as a hurricane. How can Kai possibly beat an opponent that he can't even see?"),
    (2, 36): ('Friends and Enemies', 'After Max is ambushed, Mariam discovers that Dr. K is using Power Injection to make the Bit Beast, Tyranno stronger. When Mariam destroys much of the building, she and Max must work together to find a way out. But will Mariam capture Draciel once they escape?'),
    (2, 37): ('Beybattle at the Bit Beast Corral', 'With the goal of acquiring the BladeBreakers Bit Beasts and sealing them in a rock, The Saint Shields challenge them to a match at an abandoned amusement park. The first match is Miriam versus Max, but will Max manage to win, or is Draciel done for?'),
    (2, 38): ('The Fate Of The Spark Battle', "The Saint Shields have already captured Ray's Bit Beast, Driger, and now they've set their sights on capturing Kai's Dranzer. Dunga goes into battle against Kai and the fight intensifies as the blades race along the rails of an abandoned roller coaster to what looks like their doom. Can any of them survive?"),
    (2, 39): ('The Bit Beast Bond', 'Ozuma, leader of the Saint Shields gang makes a final play for the BladeBreakers four Bit Beasts. During his battle with Tyson, it is revealed that he comes from an ancient group that is sworn to capture and contain all the Bit Beasts in the world, but will this new found knowledge give the BladeBreakers the know how to defeat Ozuma, or is Dragoon done or?'),
    (2, 40): ('Squeeze Play', 'Pleased that the Saint Shields no longer wish to seal the four Bit Beasts, Dr. K gives a new Blader, Denny, a powerful rock Bit Beast named Clarken and orders him to capture the four Sacred Bit Beasts.  Meanwhile, Zeo catches up with the Bladebreakers and shows them his invitation to the upcoming World Championships, but when Denny shows up to destroy their practice, can Zeo help them win the day?'),
    (2, 41): ("Who's Your Daddy?", "The BladeBreakers show up at the World Championship Tournament and go up into the stands to cheer on Zeo who's fighting in the preliminaries, but a shocking turn of events is about to occur for Zeo. Find out what it is when you finally meet Zeo's dad."),
    (2, 42): ('Fortunes Dear and Dire', 'Zeo focuses on Beyblade training with his father Zagart. The most powerful rock Bit-Beast named Cerberus is designated for Zeo, but he must first be able to summon it. Zeo trains furiously, but the elusive Bit Beast never fully materializes. Meanwhile, the Bladebreakers must choose their two team-pairs for the World Beyblade Championships, but what will be their teams and can Zeo really become the BladeBreakers enemy?'),
    (2, 43): ("Kai's Royal Flush", "While all that the BladeBreakers can think of are the finals, Kai can't stop obsessing about King and Queen.  With a brand new Beyblade crafted for him by Kenny, Kai longs for a rematch. But Kai isn't the only one with the royal pair on his mind. Doctor K tracks the duo down and offers them a chance to team up with her so they can capture and wield the power of the four sacred Bit Beasts together. What will King and Queen end up doing, and can Kai get his revenge on the duo?"),
    (2, 44): ('The Calm Before the Storm', "After disappearing thirty years ago, Zagart confronts Mr. Dickenson, forcing him to enter Zeo in the World Championship Finals. He reveals that Zeo is his son and that he won't show mercy when he confronts the Bladebreakers in the tournament. Meanwhile, the pairings for the finals are announced, but King and Queen want to start the fun a bit early. Can Mr. Dickenson stop chaos from occuring, or will it take someone else a bit stronger?"),
    (2, 45): ('Zeo vs. Ozuma', 'The Beyblade World Championship Finals are underway and eight teams convene to compete for the title. The BladeBreakers are shocked to see that their old friend Zeo is in the competition and Tyson confronts him to find out why he has decided to compete against them. Will Zeo reveal the truth, or can the Saint Shields knock Zeo out of the tournament?'),
    (2, 46): ('Black & White Evil Powers', 'The World Beyblade Championships continue and the next round has Tyson and Max squaring off against Kane and Jim. Kane and Jim decide to have a little practice battle at the beach. But King and Queen show up for a surprise attack. Can Kane and Jim hold off the duo, or will the BladeBreakers or Saint Shields manage to show up and save the day?'),
    (2, 47): ('Deceit From Above', "In the Semi-Final round of the World Beyblade Championships, Max & Tyson take on King & Queen. Doctor K tempts Queen into using a vicious new attack ring she's created called 'The Shredder'. Can Max and Tyson manage to overcome this new piece, or will they lose their sacred Bit Beasts?"),
    (2, 48): ('Phoenix Falling', "The second semi-final begins with Ray battling Gordo and Kai battling Zeo. Can the BladeBreakers manage to end Zeo's dreams now, or will the BladeBreakers have their worst nightmare yet come forth?"),
    (2, 49): ('The Enemy Within', "The Bladebreakers begin to lose faith in each other, and Tyson contemplates Zeo's betrayal of them. Tyson decides to confront Zeo about it, but what will be the result, and will the other Bladebreakers support him?"),
    (2, 50): ('Clash Of The Tyson', "The Championship Finals begin as Tyson faces Gordo and Max faces Zeo. Can the BladeBreakers win both matches and repeat as champions, or will a 3rd and final match decide the outcome? Also, Zeo's secret will finally be revealed. All this occurs only on this episode of V-Force."),
    (2, 51): ('Destiny of the Final Battle', 'The finals between Zeo and Tyson begin, but with Zeo being revealed to be a cyborg can Tyson gain the endurance to win this battle and remain the world champion?'),
    (3, 1): ('New Kid in Town', 'Tyson is home training kids after winning his second championship when two new challengers arrive. What do they want with the World Champion?'),
    (3, 2): ('A Team Divided', 'The new rules of the World Championships cause changes to occur to the BladeBreakers, but will they be beneficial or harmful in the long run?'),
    (3, 3): ('Invitation to Battle', "With Ray and Max leaving the Bladebreakers to go to old teams, Jin decides to test Tyson, but when Ray ends up with the note he accepts Jin's challenge instead. Who will win between these two opponents?"),
    (3, 4): ('We Were Once Bladebreakers...', "With Max and Ray having quit the team, it's up to Kenny to keep the remaining Bladebreakers together. Will he succeed?"),
    (3, 5): ('A League of His Own', "Tyson must once again prove he's the best in Block A, but a Chameleon blade has a few surprises in store for him and Kenny. Who will win he first final?"),
    (3, 6): ("You're the Man, Kai!", "It's Kai versus Daichi in the block B final. Who will become Tyson's teammate, and what surprises does Jin of the Gale have for the team?"),
    (3, 7): ('Take Your Best Shot', "The BBA Revolution practices at Tyson's place while other qualifying matches are taking place, but who will the BBA Revolution end up facing? What surprises are in store for them?"),
    (3, 8): ('Roughing It', "The new BBA Revolution team will be complete when Kai finally makes his decision as to what team he's going to be on. How will this affect the World Championships?"),
    (3, 9): ('Swiped on the Streets', 'The World Championships are about to begin, but now that Kai has left the BBA Revolution, he must side with someone else. Who will that end up being? Also, how well will Daichi and Tyson get along? Find out in this episode of GRevolution.'),
    (3, 10): ("It's a Battle Royale", 'The BBA Revolution battles White Tiger X in the first match of the World Championships, but which man will end up with the bragging rights: Tyson or Ray?'),
    (3, 11): ('The Blame Game', "Tyson has been totally out of control since Kai transferred to the Blitzkreig Boys, not to mention the defeat to the White Tigers. He can't admit it was his fault and gets into an argument with Daichi. Meanwhile Barthez leads a new team in the ways of cheating. Can Tyson and the rest of the bladers handle these new chalengers?"),
    (3, 12): ('When In Rome, Let It Rip!', 'The White Tigers battle the Barthez Battalion in the first beystage in Rome for this years world tournament. Which side will prevail? Will Ray become 2-0 and the favorite to win it all, or will the Bartez men give him a run for his money?'),
    (3, 13): ("Kenny's Big Battle", 'Tyson is pulled from the battle against the Blitzkreig Boys and replaced by Kenny. What will this do to the BBA Revolution? Can Tyson get his ego under control finally?'),
    (3, 14): ('Picking Up the Pieces', "The Blitzkreig Boys are on a role and Tala defeats Kenny with a special attack! Next up to face Tala is Daichi. Even though Kenny lost to Tala, he has found a strategy to defeat him. But will Daichi use Kenny's plan for victory?"),
    (3, 15): ('Sleepless in Madrid', 'Lee of the White Tigers X suffers a lack of sleep due to nightmares that further emphasizes his mediocre performance lately. Tired and fragile, he pushes himself hard enough to cause his Galeon to run out of control during the match against F-Dynasty! Will Ray really forfeit the match in order to help his friend?'),
    (3, 16): ('Fire and Water', 'The Blitzkreg Boys battle the PBA All-Starz, and the truth behind the Barthez Battalion blades is revealed. What will this do to the World Championships?'),
    (3, 17): ('Same Old Dirty Tricks', "Finally, BBA Revolution faces off against the Barthez Battalion! Daichi faces off against Mathilda in the first match, but, following Barthez's evil plans, Mathilda reluctantly sacrifices her Beyblade to severly damage Daichi's Strata Dragoon, making it uncapable of fighting in a tie-breaker! Can Tyson win his match to achieve victory? And will Miguel finally make a stand to their cruel coach?"),
    (3, 18): ('Beyblade Like An Egyptian', 'The Barthez Battalion members must decide whether or not to cheat in their upcoming match against the Blitzkreig Boys, but which way will they decide?'),
    (3, 19): ('One For All . . . Free For All', 'The White Tigers battle the All-Starz, but can the All-Starz handle a team that works together when they are divided at times?'),
    (3, 20): ('Burdens of a Champion', 'The BBA Revolution must battle F-Dynasty in a tag match, but who will come out as the winners and continue into the next round.'),
    (3, 21): ('Under Pressure', "Ever since his loss against F Dynasty, Tyson falls to the pressures of being world champion, so much so that he embarrasses himself during a BBA Revolution interview! Can a match with Daichi help regain Tyson's true fighting spirit at last?"),
    (3, 22): ('Sibling Rivalry', 'Raul tries to convince Julia he should battle Matilda in their battle against Barthez Battalions. Who will go to the semi-finals to meet the Blitzkreig boys?'),
    (3, 23): ('Ray And Kai: The Ultimate Face-off...', 'Ray and Kai go head to head, and the winner gets to face Tyson, but who will end up prevailing between Dranzer and Driger?'),
    (3, 24): ('Down Under, Thunder', "Down in Australia, the BBA Revolution faces off against the PPB All-Starz. Everyone seems to believe that Rick will win in his match against Daichi, but the young boy is determined to prove to everyone that he will win! Can Daichi overcome Rick's Drop Rock attack so he can meet Tala of the Blitzkrieg Boys once again in the finals?"),
    (3, 25): ('Max Attacks', "The match between the BBA Revolution and the PPB All-Starz continues! Daichi has defeated Rick, so it's Max's turn to to battle with Tyson at last. Now that he has finally resolved his personal problems, will Tyson help the team move on to the next round? Will his Dragoon Galaxy even come out of this in one piece?!"),
    (3, 26): ('Familiar Faces', 'The final rounds take place back in Japan! Equipped with his new blade, Dragoon Galaxy Turbo, Tyson and the rest of BBA Revolution must face F Dynasty once more to reach the dominating team, the Blitzkrieg Boys. Will Tyson and Daichi manage to redeem themselves from their last defeat and best Raul and Julia?'),
    (3, 27): ('What a Blast', 'The whole city is watching the semi-finals match between BBA revolution and F-dynasty in a tag-team format. Tyson and Daichi want to dethrone the tag-team champions and intend to use some of the twins own moves to do so. The winner moves on to the finals where the Blitzkrieg Boys are waiting!'),
    (3, 28): ('Changing Gears', "The finals have finally arrived and BBA Revolution gets ready to face the Blitzkrieg Boys in a heated battle. But before that can happen, a routine check-up of Tyson's Beyblade turns up a faulty gear assembly, which needs to be repaired! Time is running out, and Daichi has to stretch out his match with Tala to give Kenny the time he needs to fix Dragoon!"),
    (3, 29): ('And Then There Were Two', 'Daichi and Tala have both been thrown from the dish at the same time, resulting in a tie game. Because they are in no condition for a rematch, Mr. Dickenson rules that the next match will determine the new tournament Champion. It all comes down to Kai and Tyson.'),
    (3, 30): ('Let The Games Begin... Again!', "It's the finals of the World Beyblading Championships and the final battle pits Kai against the defending world Champion, Tyson. The fight is incredibly intense and what's even more amazing, it looks like the two combatants are so evenly matched, there might not be a winner."),
    (3, 31): ('Runaway Daichi', 'The Beyblade World Championship finally concludes with BBA Revolution as the victorious team. However, an old wound opens in Daichi as he watches Tyson get all the attention once again. Will Daichi really leave the team for good?'),
    (3, 32): ('Beyblade Idol', "The BBA has been sold out, meaning Mr. Dickenson has no control over this mysterious new group, the Beyblade Entertainment Global Association: BEGA. Determined to find out what's going on, Tyson, Daichi, and Max challenge BEGA's mascot, the pop sensation, Ming Ming, to a battle! And, afterwards, Tyson meets a familiar face..."),
    (3, 33): ('Out of Their League', "Boris returns after two years of travelling, and explains what he has seen has changed him and inspired him to create BEGA, in an effort to convice the gang, he gives Tyson, Max, Daichi and kenny a tour of their facilities. Tyson finds out BEGA aren't slacking when he battles Crusher, who's motives may change Tyson's mind about Boris."),
    (3, 34): ('The Mysterious Mystel', 'At China, Ray and his White Tiger X teammates return to their usual life routine until the next World Championship until they encounter a strange and mysterious youth named Mystel. Will Ray be able to trust this stranger, especially after Mystel claims that Tyson is an official member of BEGA?!'),
    (3, 35): ('Pros and Ex-Cons', "Tyson, still thinking whether Boris has changed at all, is unsure about joining BEGA. Tala, Spencer, and Bryan go to confront Boris once again and shut his organization down for good. The Blitzkrieg Boys thrash their first three opponents, but Bryan and Spencer are beaten by Garland, who is one of BEGA's top bladers! Will he be too much for even Tala to handle?"),
    (3, 36): ('Boris, the Blade Stops Here', "In order to bring Boris' plan to a halt, Tala challenges Garland of Team Bega to a Beyblade match. But, Garland proves to be more than a match for him! Is Tala fighting a losing battle?"),
    (3, 37): ('The Bega Challenge', "Tyson accepts Boris' challenge to a five-on-five Beybattle for the future of the world of Beyblade. But, things are made worse when Kai joins BEGA and Hiro, as Jin of the Gale, becomes their new coach! It's up to Ray to bring Tyson back to his senses. But, since BEGA rules state that those who are not members cannot purchase new Beyblade parts, is this a battle they may end up regretting?"),
    (3, 38): ('Bega on the Rise', "While Tyson and the others find a way to make their own Beyblades, BEGA's influence continues to spread throughout the world. Hiro requests to coach BEGA's secret weapon, Brooklyn, but this young prodigy has a few surprises in store. Is it possible to be that powerful when Brooklyn never practiced a day in his life? Kai doesn't think so!"),
    (3, 39): ('Rebel Alliance', "In a miraculous turn of events, the past teams from the recent tournament, White Tiger X, PPB All-Starz, F-Dynasty, and Barthez Battalion joins Tyson and company in their battle against BEGA. With Emily and Miguel's help, Kenny manages to complete the first of the new Hard Metal Series of Beyblade, Dragoon Metal Storm! But, is it too much for even Tyson to control?!"),
    (3, 40): ('Back to Basics', 'Training camp continues as Tyson, Daichi, Ray, and Max strive to control their new HMS Beyblades. After several failures and humorous chase scenes, Tyson and the others must look into their hearts to find the answer of how to master complete control. It might even take them back to their childhood...'),
    (3, 41): ('And Justice-Five For All', "Under the pretext of gaining more supporters, BEGA holds a qualification tournament to decide the organization's five bladers they'll use in the Justice 5. Garland, Crusher, Ming Ming, and Mystel all secured their entries, and Kai ironically faces Brooklyn for the fifth spot. Will Kai defeat BEGA's secret weapon and get to face Tyson again in the end? Or will the mysterious Brooklyn demonstrate a skill unfathomable to all?"),
    (3, 42): ('When You Wish Upon A Star', 'Kai tries his best, but he is ultimately outmatched by Brooklyn. So, the BEGA team has been decided, and Tyson\'s team, the newly-named G-Revolutions, must act accordingly. While he buys a bit more time with ""Mister X"" as their fifth member, Tyson holds on to the wish that HE would join his team...'),
    (3, 43): ('Sing Ming Ming Sing!', 'For the first match, Daichi of Team G-Revolutions faces off against Ming Ming of Team Bega. But during the course of the match, the young pop star has won over the entire crowd, even Kenny! Can Daichi manage to overcome his most formidable opponent by far?'),
    (3, 44): ('Refuse to Lose', "The second match against BEGA begins as Ray does battle with the towering Crusher. Crusher's sister, Monica, is having her operation at the same moment, and he must win if he is to pay the expenses needed. Ray fights with the strong desire to save the future of all that is Beyblade, but will it be enough to overcome Crusher and his love for his sister?"),
    (3, 45): ('Max to the Maxx', 'Team G Revolution have two consecutive losses, so Max is given the pressure to win or face elimination. Can Rick give Max the encouragement he needs to face Mystel in the third match?'),
    (3, 46): ('The Return of Kai', "As Tyson trains intensively for his two consecutive matches against Brooklyn and Garland, a lifeless Kai visits Tala in the hospital and finds Dranzer MS beside him. The new Beyblade literally brings life back in Kai's eyes, and he desperately tries to gain control over it. Can F-Dynasty's coach, Romero, help him out so Kai will be able to rejoin his old team?"),
    (3, 47): ("Now You're Making Me Mad", "The fourth match begins with a great surprise. Kai has joined the G-Revolutions! And he demands a rematch with Brooklyn using his new blade, Dranzer MS. Will Kai just lose again to Brooklyn and Zeus' awesome dark powers? Or will his strong emotions turn the tide?"),
    (3, 48): ('Beyblading Spirit', "The fourth match between Kai and Brooklyn continues! Holding to the little faith he has left in his teammate, Tyson continues to cheer Kai on. As the battle wages on, with every move Brooklyn uses against him, Kai refuses to stay down! Brooklyn finally begins to lose composure to Kai's burning passion for Beyblade, but will the first win for G Revolutions come without a price?"),
    (3, 49): ('Principles of Victory', "It's a grudge match between the two team leaders, Tyson and Garland, in the fifth match! As the descendent of a family who dominates all the world's sports, Garland plans to uphold the family honor by winning this match. Will Tyson be able to stand up to this powerful Beyblader?"),
    (3, 50): ('Welcome to My Nightmare', "G Revolutions and the BEGA Bladers are now tied with two wins, two losses, and a draw. So, a sixth and final match has been announced! But, Boris seems to have other plans when he sends Crusher and Ming Ming to attack Tyson back at his home. This evil man's true colors are beginning to rise to the surface, and loyalty is torn between him and the BEGA Bladers. And what about Brooklyn? Ever since his defeat against Kai, his fate now walks an even darker path..."),
    (3, 51): ("Brooklyn's Back", "Finally, it's the tiebreaker match, Tyson versus Brooklyn! But, Brooklyn has changed for the worst after his defeat against Kai, and he completely submits to the seductive darkness of Zeus. This incredible power even threatens the entire world! Will Tyson be able to defeat Brooklyn at this level of intensity?!"),
    (3, 52): ('Beybattle for the Ages', "The match continues, and Brooklyn's dark powers may be too much for Tyson. But, with his old teammates behind him and with the power of Dragoon, Tyson will fight to the very end! And after this climatic battle, it WILL be the end..."),
}

TNBA = {  # The New Batman Adventures (1997), IMDb: 13 + 11 eps, keyed on (season, episode)
    (1, 1): ('Holiday Knights', 'The heroes and villains of Gotham City have various adventures during the Christmas holiday season.'),
    (1, 2): ('Sins of the Father', 'A young street kid finds himself hunted by Two-Face and the boy insists that he help Batman stop the villain.'),
    (1, 3): ('Cold Comfort', 'Batman and Batgirl hunt Mr. Freeze who is on a destructively nihilistic campaign.'),
    (1, 4): ('Never Fear', 'The Scarecrow threatens to unleash a powerful new toxin on Gotham City that removes all fear, leaving its victims unafraid of deadly danger. Complications arise when Batman is exposed to the gas.'),
    (1, 5): ('You Scratch My Back', "Catwoman entices the estranged Nightwing to cooperate with her against a gangster over Batman's wishes."),
    (1, 6): ('Double Talk', 'Arnold Wesker, The Ventriloquist, is released from Arkham Asylum, deemed a healthy man – only to discover that his alternate personality Scarface may still be struggling to return.'),
    (1, 7): ("Joker's Millions", 'A destitute Joker unaccountably inherits a fortune from a hated rival, only to find out the hard way why.'),
    (1, 8): ('Growing Pains', 'Robin tries to help a mysterious lost little girl against the equally unknown man pursuing her.'),
    (1, 9): ('Mean Seasons', 'Batman and Batgirl oppose Calendar Girl, a mysterious woman who is attacking various youth oriented media events.'),
    (1, 10): ('The Demon Within', 'Klarion the Witch Boy takes control of Etrigan the Demon and the Dynamic Duo must stop his destructive mischief.'),
    (1, 11): ('Over the Edge', 'Batman and his allies apparently have their secret identities exposed and are now hunted by the police.'),
    (1, 12): ('Torch Song', 'A rock singer is stalked by an obsessive pyrotechnician turned supervillain, Firefly.'),
    (1, 13): ('Love Is a Croc', 'Seeing a kindred spirit, Baby-Doll springs Croc from custody to be her lover and partner in crime.'),
    (2, 1): ('The Ultimate Thrill', 'Batman contends with Roxy Rocket, a stuntwoman-turned-criminal who gets a real thrill out of taking dangerous risks.'),
    (2, 2): ('Critters', 'A ruined agricultural breeder of dangerously oversized livestock plots his revenge on Gotham City.'),
    (2, 3): ('Cult of the Cat', 'Catwoman is pursued by a fanatical cat themed cult.'),
    (2, 4): ('Animal Act', "The animals from Nightwing's old circus are now inexplicably committing crimes."),
    (2, 5): ('Old Wounds', 'Dick Grayson reveals to his successor the secret of the strained relationships with his mentor and Barbara Gordon.'),
    (2, 6): ('Legends of the Dark Knight', 'Several children give their widely varying opinions of who they think Batman is.'),
    (2, 7): ("Girls' Night Out", 'When Livewire escapes in Gotham City, Supergirl and Batgirl team up to find her, but the supervillainess has joined with Harley Quinn and Poison Ivy herself.'),
    (2, 8): ('Chemistry', 'Bruce Wayne falls for and marries the perfect woman who has a dark secret.'),
    (2, 9): ('Judgment Day', 'Batman investigates the sudden appearance of "The Judge," a faceless vigilante who battles Gotham City\'s supervillains with lethal force.'),
    (2, 10): ('Beware the Creeper', 'The Joker throws a reporter into a vat of chemicals and turns him into the manically wacky superhero, The Creeper.'),
    (2, 11): ('Mad Love', "Harley Quinn tries to impress her love while the origin of her career as The Joker's sidekick is revealed."),
}

# TNBA in production order (how Fizz's library numbers it; DCAU Wiki "Prod. Order"),
# mapped to IMDb's airing (season, episode)
TNBA_PRODUCTION = [
    "Sins of the Father", "Holiday Knights", "Cold Comfort", "Double Talk", "You Scratch My Back",
    "Never Fear", "Joker's Millions", "Growing Pains", "Love Is a Croc", "Torch Song",
    "The Ultimate Thrill", "Over the Edge", "Mean Seasons", "Critters", "Cult of the Cat",
    "Animal Act", "Old Wounds", "The Demon Within", "Legends of the Dark Knight", "Girls' Night Out",
    "Mad Love", "Chemistry", "Beware the Creeper", "Judgment Day",
]
TNBA_BY_NAME = {name: key for key, (name, _d) in TNBA.items()}

# The Sifl & Olly Show: S1 (20) + S2 (20) TheTVDB aired order, S3 TMDB Lost Episodes (27), S4 IMDb (14); feed '101' = S01 E01.
# Segments joined with " / ". No text -> SIFL_OLLY_SHOW.
SIFL_OLLY = {
    (1, 1): ('Stealth', 'Intro: Handle It / Interview: Stealth / Rock Fact: What Mysterious Coincidence Links Prodigy to Pink Floyd? / Song: "It\'s Okay (Cindy\'s The Hostess)" / Chat: Stealing Tires / Precious Roy: Lice Monkeys / Calls: Loser Elvis, ATM Card, Landlord (Monkeys) / Chester: Tap Dancing Tribe / Rock Fact: What Strange Power Links Mariah Carey To Marine Life? / Chat: Holographic Barbie Van / Interview: Champs 1 on the Moon / Calls: Problem in the Bathroom, Test Cheater / Almost The End: "Rock & Roll Show"'),
    (1, 2): ('Waking with Ruby', 'Intro: Cell Phone / Interview: Waking With Ruby / Song: "Answer the Phone" / Rock Fact: Which female lead singer\'s life depends on a rare gem? / News: Weather Girl and Olly / Chat: Preposition / Precious Roy: Pet Piercers / Song: "World Music" / Calls: Counterfeiting, Black Magic, Abe Lincoln / Chester: Doughnut / Rock fact: Are rumors true that the band Sugar Ray can fly? / Chat: Secret Passageways / Interview: Tooth Fairy / Almost The End: "Tooth Decay"'),
    (1, 3): ('Functions of the Family', 'Intro: Déjà Vu / Interview: Show Waiting (Functions of the Family) / Calls: Prank Caller, Mrs. Olly (Cigarettes) / Rock Fact: What sultry artist mysteriously appeared to frontline soldiers during Desert Storm? / Song: "She\'s A Carrot" / Chat: Ice Age / Precious Roy: Sasquatch Feeder / News: Aesop Jones (Doughnuts) / Calls: Landlord (Windmill), Taster, Jealous Robot / Chester: Letters (Dreams) / Rock Fact: How does the Pope get his daily dose of the Beastie Boys? / Chat: Secret Passageways / Interview: Hitchhikers / Almost The End: "Just What I Needed"'),
    (1, 4): ('Breakfast Serial', 'Intro: Clueless Chester / Interview: Show Waiting (Breakfast Serial) / Calls: Box, Tongue Twisters / Rock Fact: What is the secret link between Baywatch and Björk? / Song: "Claire Danes" / Chat: Word Association / Precious Roy: Pirate Cripplers / News: Cheese Boy / Rock!: Beatboxing / Calls: Star Wars fanatic, Star Wars fanatic, Insector / Chester: Fabulous Lover / Rock Fact: Which female pop singer left 300 lb men in pools of their own blood? / Chat: Propulsion / Interview: Bernard Spockman / Almost The End: "Star Worlds"'),
    (1, 5): ("We're Sifl & Olly", 'Intro: We\'re Sifl and Olly / Interview: Grout and Rex Morgan / Calls: Bear and Cabin, Mexican Jumping Bean Bag, Bear and IRS / Rock Fact: What strange ritual do the Beastie Boys perform to stay in shape? / Song: "Weird Day" / Chat: Turpentine and Gasoline / Precious Roy: Insta-Jerky / News: Teleprompter / Calls: Waffles in the VCR, Short, Seagulls, Scare-hookers / Chester: Pegasus / Rock Fact: What hidden talent does Celine Dion hide from her fans? / Chat: Copies of Movies / Interview: Plants / Almost the End: "Fake Blood"'),
    (1, 6): ('Blacklisted Nursery Rhymes', 'Intro: Night Hours / Interview: Blacklisted Nursery Rhymes / Calls: Problem in the Bathroom, Test Cheater, Landlord (Waterslide) / Rock Fact: What human oddity will forever link Björk and Will Smith? / Song: "Country Boy" / Chat: M-80 / Precious Roy: Nite Vision Goggles / News: Teleprompter / Calls: Dungeon Master, Wart Gems, Mary\'s House / Chester: Pet Peeves / Rock Fact: What is Queen Latifah\'s real name? / Chat: Gifts for Robots / Interview: Giganticus the Elephant (Olly) / Almost The End: "Lullaby"'),
    (1, 7): ("Sifl's Robot", 'Intro: Sifl\'s Robot / Calls: Landlord (Giraffes), Sifl, Loser Elvis / Rock Fact: What did U2 use for power instead of electricity to create their albums? / Chat: Robots Are Better / Interview: Winona Ryder (Battery) / Chester: Letters (Sign, Chicken) / Song: "I Know What Boys Like" / Intro: Cereal Eater / Interview: Woody Wilson / Rock Fact: Which singer could destroy the world easiest if he or she was a giant turtle? / Chat: Side-show Freaks / Precious Roy: Squirrel Zapper / News: Rabbit News / Almost The End: "Performance Art"'),
    (1, 8): ('Interview with Scanners', 'Intro: The Satellite Is Busted / Interview: Scanners / Rock Fact: Which rock artist has his or her face carved into Mt. Rushmore? / Song: "Star Pilot" / Chat: Aquarium / Precious Roy: Civil War Corpses / Calls: Show Fan, More Gravy Cinderella, Sifl, Mrs. Olly (Slouching) / Chester: Backup Singers / Rock Fact: Why did Abba cross the road? / Chat: Pizza Tie / Interview: Peto and Flek / Calls: Box, Crescent Fresh Dude / Almost The End: "Stolen Holiday" (Chester)'),
    (1, 9): ('Pac-Man The Movie', 'Intro: Pac-Man the Movie / Interview: Black Hole (Olly & Sifl Show) / Rock Fact: How did the band Jethro Tull get their name? / Song: "Convoy" / Chat: Sugar Glass Teeth / Precious Roy: CAT Scan Glasses / News: Rapping The News / Calls: Fred, Wasted Animator, Yoga Accident / Chester: Gardening / Rock Fact: How is the band Menudo linked to heavy metal? / Chat: $70 / Interview: Johnson High School Marching Band / Calls: Dungeon Master / Almost The End: "Dolores"'),
    (1, 10): ("Chester's Pet Fax Machine", 'Intro: You Look Fat / Interview: Chester\'s Pet Fax Machine / Rock Fact: How did the band Pink Floyd get their name? / Song: "Oh When I\'m Dead" / Chat: Reverse Déjà Vu / Precious Roy: Chicken Flavored A / C / News: Cheese Boy (Saab) / Calls: Cody, King of Japan, UFO Photographer / Chester: Meet Chester / Rock Fact: What classic rock band\'s albums are extremely important to NASA\'s space exploration? / Rock!: You\'re Off the Handball Team / Chat: You\'ve Grown 3 Inches / Interview: KISS Drummers That Didn\'t Make It / Almost The End: "Rock Balls"'),
    (1, 11): ('Dirk Steiner, MTV Programmer', 'Intro: Tough To Do Every Day / Interview: Dirk Steiner / Calls: Landlord (Monkeys), Kinky Fork / Rock Fact: What fashion designer moonlights as a frontman for a popular heavy metal band? / Song: "Monkeys and Dogs and Cats and Chicks and Dudes and Trucks and Cars (and Ten-Speeds)" / Chat: Mouse-Driven Pigeons / Precious Roy: Home Pregnancy Test / News: Thought Helmet / Calls: Box, Tongue Twisters, Too Many Dares / Chester: Bubbles / Rock Fact: What does the Wu Tang Clan have in common with The Grateful Dead and Björk? / Chat: Drink the Potion / Interview: Poets / Almost The End: "Beat Poet"'),
    (1, 12): ('Bug on TV', 'Intro: Bug On TV / Interview: Smoosh Television / Rock Fact: What 50s rocker\'s first job could be described through a tongue twister? / Song: "World Music" / Chat: Food Sculpture / Precious Roy: Bottomless Pool / Calls: Prank Caller, Illume, Mrs. Olly (Cigarettes) / Chester: Exercise / Rock Fact: Which rocker was David Copperfield\'s magic assistant? / Song: "Dude\'s House" / News: Robot Weatherman / Chat: Spike-o-gram / Interview: The Sun (Olly) / Almost The End: "Seasons In The Sun" (Chester)'),
    (1, 13): ("You're Off the Handball Team", 'Intro: You\'re Off The Handball Team / Interview: Crappy Jobs / Rock Fact: Which rocker could actually live up to seven weeks without his head? / Song: "A Girl Named Tina" / Chat: Vacation Pictures / Precious Roy: All-Purpose Muzzle / News: Thought Helmet / Calls: Problem in the Bathroom, Test Cheater, Landlord (Waterslide) / Chester: Wanderer / Rock Fact: What would happen if you cooked and ate a Jamiroquai CD? / Chat: Engine Talk / Interview: Clixby Decimal / Calls: Sandals / Almost The End: "The Math Song"'),
    (1, 14): ('Champs 1 & Crackers', 'Intro: Precious Roy Freakout / Interview: Champs 1 & Crackers / Rock Fact: What do Bill Cosby and female rock star Björk share in common? / Song: "Haunted Spaceship" / Chat: Octangularly Yours / Precious Roy: Miracle Dirt / Interview: Centenarian Centerfold, Mushroom / News: Aesop Jones (Mac & Cheese) / Calls: Bear and Cabin, Mexican Jumping Bean Bag, Bear and IRS / Chester: Langauge of Love / Rock Fact: Stay tuned for a strange but true fact about Michael Nesmith\'s mother. / Chat: Parker / Interview: Gambling / Almost The End: "Rock Stars"'),
    (1, 15): ('Déjà Vu', 'Intro: Déjà Vu / Interview: Vernon Merbyl / News: Serena Dumps Sifl / Rock Fact: What male singer has been in every single rock band since 1975? / Song: "Crescent Fresh" / Song: "Llama School" / Chat: African Amusement Park / Precious Roy: Mood Tooth / Calls: Wilma, Jargon Scott, Enterprise Inc. / Chester: Language of Love / Rock Fact: What do you do if you can\'t think of a good rock fact for the day? / Rock!: Beatboxing / Interview: Peto & Flek / Almost The End: "Rock & Roll Friends"'),
    (1, 16): ('Interview with an Orgasm', 'Intro: Embarrassed / Interview: Orgasm and G-Spot / Rock Fact: Which rapper has the most costly hairstyle in the world? / Rock: "Dude\'s House" / Chat: Junior-High Dropouts / Precious Roy: Scare-Hooker / Calls: Juan\'s Lover, Aftershave Drinker, Lover Follow-Up / Chester: Alien Landing / Rock Fact: What was the shocking inspiration behind Pearl Jam\'s name? / Chat: Red October Morning / Interview: Centenarian Centerfold, Mushroom / Almost The End: "Llama School"'),
    (1, 17): ('Spelling Bee 2000', 'Intro: Gathering Oneself / Interview: Jessica Edwards Spelling Bee 2000 / Rock Fact: Which rock star was also a famous race horse? / Song: "Spitter" / Chat: Cinderland / Precious Roy: Parrot Tranquilizers / News: Serious Anchor / Calls: Internet Lover, Sandals, Tapeworm Advice / Rock!: "Rock Balls" / Chester: Byrd / Which rock star had the highest GPA in college? / Chat: Wondo\'s Chocolate Factory / Interview: Bloopers, Blunders, and Boo-Boos / Almost The End: "Laser Eyes"'),
    (1, 18): ('Interview with the Center of an Atom', 'Intro: Getting Organized / Interview: An Atom in Elvis\' Comb / Rock Fact: What rock band strikes fear into the hearts of all dentists? / Song: "Lady For Gravy" / Chat: Intimacy With a Gorilla / Precious Roy: TV Diapers / Rock!: "Fake Blood" / Calls: Landlord (Monkeys), Kinky Fork, Monkeyland / News: Anita Zest Breakdown / Chester: Air Hockey Table / Rock Fact: What fact about Stevie Wonder do most history books fail to tell you? / Chat: Icelandic Tigers / Interview: Pat Lacey (Olly) / Almost The End: "Spooky Car"'),
    (1, 19): ('Interview with Mars', 'Intro: Surprise / Interview: Mars / Calls: Show Fan, Mrs. Olly (Slouching) / Rock Fact: Which Canadian rocker unraveled the mysteries from within the candy corn? / Song: "Cooties" / Chat: Party Bus / Precious Roy: Edible Sandals / News: Psychic Traffic Report / Calls: Saint Peter, Mayor of Transylvania, Goth Girl / Chester: Cody\'s Van / Rock Fact: How are the Great Pyramids linked to Rock n\' Roll? / Chat: Sports Scores / Interview: Death / Almost The End: "(Don\'t Fear) The Reaper"'),
    (1, 20): ('Cereal Salesmen', 'Intro: Interview Excitement / Interview: Cereal Salesmen / Rock Fact: What rapper can actually lift 500x his own weight? / Song: "(Up Here In) The Cabinet" / Calls: Prank Caller / Chat: Spray-Painting Poodles / Precious Roy: Ass-Lift 800 / News: Grout / Calls: Cornography, Sticky Hands, Cindy the Prostitute / Chester: Hobbies / Rock Fact: What classic rocker had the most profound effect on communication? / Chat: Jerry\'s Diner / Interview: Sex Girl / Almost The End: "Prostitute Laundry"'),
    (2, 1): ('Snailsuit Chester', 'Calls from the Public: Pennywhistle Swallower, Gremlin Exterminator, Zafo, Alien / Snailsuit Chester / Olly Moondust sings: "Star Lover" / Precious Roy\'s Elf Hotel / Interview: President of Shadows Inc. / Kickin\' It Old School: "Fake Blood" / Interview: Brett the Gremlin / Chester: Getting Into TV / Craig Allen sings: "The Elf Song"'),
    (2, 2): ('Naked Girl', 'Calls: Olly\'s Mom (Fafoo\'s Recital), Madame Dominique / Chester: Naked Girl / Song: "Remember" / Precious Roy\'s Disaster Suit / Interview: Olly, Sifl & Chester Read Their Diaries / Kickin\' It Old School: "Rock and Roll Friends" / Interview: Peto & Flek (Lost Episodes) / Letters to Chester: How To Break In Jeans / Song: "Empty Zippo Blues (Olly\'s Dylan Song)"'),
    (2, 3): ('Sex Girl Intro', 'Sex Girl Intro / Calls: Cres Dude (Uncres), Webby Avalton, Mindblow / Chester: Tranquilized / Song: "Hawaiian Rap" / Precious Roy\'s Hooker Monkeys / Interview: Sex Girl Returns / Kickin\' It Old School: "Prostitute Laundry" / Interview: Cooking With Aesop Jones (Waffles) / Letters to Chester: Picture Pose / Song: "Hair Of The Dog (Now You\'re Messin\' With A Son of a Bitch)"'),
    (2, 4): ('Modern Lover', 'Calls: Warlock Wannabe, Zafo (Mt. Rushmore), Meteor / Letter To Chester: Modern Lover / Song: "65 & Over & Over" / Precious Roy\'s All Purpose Juicer / Interview: Breakfast Serial 2 / Kickin\' It Old School: "Performance Art" / Interview: Hitch-hiker (Hit by the Car) / Chester: Water & Magnet Collector / Song: "Soda Pop (the magnetic car song)"'),
    (2, 5): ('Weed Puller & Secret Finger Fan Club President', 'Calls: Jethro Tull Fan, Tattoo Guy & Landlord sing "Crescent Fresh Song" with Sifl & Olly / Chester: Weed Puller & Secret Finger Fan Club President / Song: "State Capital Song" / Precious Roy\'s ATM Card / Interview: Via Sattellite to Click Whittaker (Blender) / Kickin\' It Old School: "She\'s A Carrot" / Interview: Sifl & Olly Race with Narration by Onion / Letter To Chester: Mean Boss / Song: "Dear Brenda"'),
    (2, 6): ('Sifl & Olly Go to the Mall', 'Sifl & Olly Go To The Mall / Chester Wants to Watch / Song: "Heart Of Glass" (Originally by Blondie) / Precious Roy\'s Cannibal Cookbook / Calls: E-Mailer, Aquaman, Babe (Paul Bunyan\'s Ox) / Kickin\' It Old School: "Claire Danes" / Interview: The Internet / Letter To Chester: First Memory / Song: "I Got Vibes"'),
    (2, 7): ('Squirrels', 'Calls: Nail in the Head, Julio (Bird) / Chester: Squirrels / Song: "Lonely Sexy Heart (Robot Ballad)" / Precious Roy\'s Electric Teeth Whitening System / Interview: America\'s Funniest Home Faces of Tragedy / Kickin\' It Old School: "Haunted Spaceship" / Interview: Via Sattellite to The Earth / Letter to Chester: Crazy With The Women / Song: Chester Sings "Going up the Country"'),
    (2, 8): ('Talking Monkeys', 'Calls: Chip Daisy the Trivia King, Cindy Bolland Phone Sales, Jargon Scott & His Legless Dogs Returns, Teacher / Chester: Talking Monkeys / Song: "Menudo" / Precious Roy\'s Pocket Rancher / Interview: Becky Sixteen Interviews Sifl & Olly In The Future / Kickin\' It Old School: "Tooth Decay" / Interview: Sifl Pays Back The Mafia / Letter To Chester: Ice Breaker / Song: "Tangerine"'),
    (2, 9): ('Hippie Indian', 'Calls: Mrs. Sifl, Daycare Mom, Pizza Order / Chester: Hippie Indian / Song: "Electric Oven" with Delictush Sexplosius / Precious Roy\'s Laser Peeler / Interview: Cooking With Aesop Jones (Mashed Potatoes) / Kickin\' It Old School: "Laser Eyes" / Interview: Sifl This Is Your Life / Letter To Chester: Kissing Advice / Song: "Sunny Side Up"'),
    (2, 10): ("'The Nuclear Decapitator with a Bad Attitude' Rollerderby King", 'Calls: Marty\'s Grandpa, Funeral Home Elvis, Goth Girl / Chester: \'The Nuclear Decapitator with a Bad Attitude\' Rollerderby King / Song: "Heart Attacks" / Precious Roy\'s Hickey Doohickey / Sifl & Olly Play Pong / Interview: Battle of the Bands — Kee Kee & The P.P. Gang, Sgt. Blind Kiwi Tarzan, Yeah / Kickin\' It Old School: "He\'s Up There In the Cabinet" / Interview: Testosterone & Estrogen / Letter To Chester: Damp Rag Windy Ass / Song: "Dr. Puberty"'),
    (2, 11): ('Dr. Bubba the Spy', 'Chester: Dr. Bubba The Spy / Interview: Delixir Sorbaño\'s Circus of Freaks — The Bearded Beard, Susan, The Spice Girls, The Breathing Salami, Inside-Out Man, Chester / Song: "Hellfire (Rain On You)" / Precious Roy\'s Mr. Ptootie Head / Calls: Dr. Bubba\'s Chester Impersonation, Cres Dude (Starting a Cres Band), Ziggy Starmaker / Kickin\' It Old School: "Country Boy Song" / Interview: John from Champs 1 (Chicken Robot Companion) / Chester Needs To Spit / Song: "The Days of the Week"'),
    (2, 12): ('Sexy Ghost Intro', 'Chester: Sexy Ghost Intro / Calls: Ex-Janitor, Phillip the Screwdriver, Landlord (Crocodile Moat) / Chester: Rain Tap Dance / Kickin\' It Old School: "You\'re Off The Handball Team" (Orange & Blue Strobe) / Precious Roy\'s Natural Pest Control / Interview with Ghosts: Candy, Waterbed Biter, Stacey / Song: "Necronomicon V5.6" / Interview: Creb Apgar, Chachi Longbow, Alien / Chester\'s Cereal: Dynamite Dig-Ums / Song: "Touch-A, Touch-A, Touch Me" (from The Rocky Horror Picture Show)'),
    (2, 13): ('Chester: The Actor', 'Calls: Eddie Calls Back, Julio (Party), A Hoe, Eddie Again / Chester: The Actor / Song: "Hound Dog" / Precious Roy\'s Defrosted Cro-Magnon Slaves / Interview: Olly as Inventor Pat Lacy / Kickin\' It Old School: "Star Pilot" / Chester Interviews Dynamite Dog & Wow the Worm / Chester: Chicken Sex Guesser / Chester Sings "Shiny Girl (Super Super Special Super Day)"'),
    (2, 14): ('Chester Takes an IQ Test', 'Calls: Sifl from Jail, Johnny F***ing Appleseed, Sifl Clone, Sports Talk / Chester Takes an IQ Test / Song: "Speed Reading" / Precious Roy\'s "Dangerous Don\'t" Dolls (Betty Blade, Electrocutie Kitty, Pete Heat) / Interview with Sifls and Olly Clones / Kickin\' It Old School: "Weird Day" / Interview: Grout\'s Trivia Trapezoids with Stealth, Precious Roy, Chester & Cres / Letter to Chester from Dewey Kraus in Prison / Song: "I Sure Do Miss The 80\'s"'),
    (2, 15): ('Chester Spanish Intro', 'Chester Spanish Intro / Calls: Japanese Caller, Russian Caller, Canadian Caller / The Chester Show / Song: "The English Song (Redrum)" / Precious Roy\'s Foot-Long Hamsters / Interview: Backs Stabbath (MTV Exec), TV Show Pitches: Pants, Real Jail, Monkey & Whore Monster Truck Tug-O-War / Kickin\' It Old School: "Llama School" / Interview with Olly\'s Ex-Girlfriends: Kendra, Delilah, Claudia, Rachel / Chester: Easy Like Sunday Morning, Slurpee Time / Song: "Whatever"'),
    (2, 16): ('Chester King of Strippers Intro', 'Chester King of Strippers Intro / Calls: Cyclops, Julio (Crazy Dream), Egg-Eyes, Girl Cyclops / Chester & Sifl are Speechless / Song: "El Rocko Mundo" / "Hey Bert" Segue / Precious Roy\'s Electric Cigarettes / Stealth Intro / Interview: Stealth Returns / Kickin\' It Old School: "Oh, When I\'m Dead" / Interview: Orgasm & G-Spot Return / Chester Names A Baby / Song: "We\'re Not Gonna Take It"'),
    (2, 17): ('Psychic, Language of Love', 'Calls: Pet Snake, Pet Fish, Quiet / Chester: Psychic, Language of Love / Song: "Dr. Booty" / Precious Roy\'s Magnetic Babysitter / Olly\'s Raspberry Flashback / Interview: Stuntman Click Whittaker (Blender) / Kickin\' It Old School: "It\'s Okay (Cindy\'s The Hostess)" / Interview: Bloopers, Blunders & Boo Boos (Puking Dog) / Chester\'s "Pet" / Song: "The Panda (Chapter 1)"'),
    (2, 18): ('Sleeping Like a Bat', 'Calls: Icky Starmaker, Uncle Bilbo, Screaming Schoolgirl, Dial-a-Psychic / Chester: Sleeping Like A Bat / Song: "Move Your Feet (Opera)" / Precious Roy\'s Pet Power Plant / Interview: Via Satellite To Becky Sixteen In Prehistoric Time / Kickin\' It Old School: "Answer My Phone" / Interview: Functions Of The Family with Paul Rogers & His Daughter / Chester: Recipe / Song: "Sailin\' \'Round the Ocean"'),
    (2, 19): ("Chester's Blanket Fort Love Palace", 'Calls: Jeep Fixer, Olly\'s Mom (Birthanxmas), Bike Pump / Chester\'s Blanket Fort Love Palace / Song: "Blister In The Sun" (Originally by The Violent Femmes) / Precious Roy\'s Self Defense Kit / Interview: Via Satellite To The Royal Family of Atlantis / Kickin\' It Old School: "Convoy" (Originally by C.W. McCall) / Interview: X & O Show with Vicious Coy & Blister / Chester\'s Skin Care Tips / Song: "Partytime Loser (Live In Toronto)"'),
    (2, 20): ('Ninja Final Exam', 'Calls: Ninja Rayanne, Toilet, Landlord (Mining Operation) / Chester: Cereal Factory / Song: "Leader of the Gang" / Precious Roy\'s Security Landscaping / Interview: Kip the Burglar / Kickin\' It Old School: "Gravity Defying" / Interview: Ninja Final Exam / Chester: Gravity / Song: "Ninja of the Night"'),
    # S3 = TMDB 'The Lost Episodes' (names only; desc -> SIFL_OLLY_SHOW)
    (3, 1): ('Show Intro', None),
    (3, 2): ('Calls from the Public', None),
    (3, 3): ("You've Got a Song", None),
    (3, 4): ('Precious Roy - Luxury Coffin', None),
    (3, 5): ('Dudes', None),
    (3, 6): ('Movie Clips', None),
    (3, 7): ("What's in the Center?", None),
    (3, 8): ('Precious Roy - Luxury Coffin', None),
    (3, 9): ('Clown in Prison', None),
    (3, 10): ('Peto & Flek', None),
    (3, 11): ("Puddin' Tane", None),
    (3, 12): ('Calls from the Public (Santa and Satan)', None),
    (3, 13): ('Apple Man for President', None),
    (3, 14): ('Precious Roy - Black Hole Vacuum Cleaner', None),
    (3, 15): ('Internet Killet the Video Star', None),
    (3, 16): ('The Bermuda Triangle Day Parade', None),
    (3, 17): ('Bomb Diggity', None),
    (3, 18): ('The Stifl and Molly Show', None),
    (3, 19): ('Halloween Song', None),
    (3, 20): ('Precious Roy - Ghost Night', None),
    (3, 21): ('Rock It Through the Wasterland', None),
    (3, 22): ('Olly Meets Tony Hawk', None),
    (3, 23): ('Wizard', None),
    (3, 24): ('Interview with Uranus', None),
    (3, 25): ('Call from the Public (Siamese, Anti-Beast, Fire)', None),
    (3, 26): ('Precious Roy - Secret Agent Gear', None),
    (3, 27): ('Western Wildcats', None),
    # S4 = IMDb (2012 web episodes)
    (4, 1): ('Easy as Pie', 'Olly wakes Sifl and convinces him to make a new show with a song.'),
    (4, 2): ('Kinetic Demo', None),
    (4, 3): ('Calls from the Gamers', None),
    (4, 4): ('Red Head Redemption', None),
    (4, 5): ('Feed the Shark', None),
    (4, 6): ("Olly's Top 3", None),
    (4, 7): ('Fellout Las Vegas', None),
    (4, 8): ("Cloud's Edge", None),
    (4, 9): ('Mach Effect 3', None),
    (4, 10): ('View Counts', None),
    (4, 11): ('Games of Deceit', 'Sifl and Olly review a video game that parodies video games that rely on lying, trickery, and misleading game mechanics.'),
    (4, 12): ('Calls from Gamers', 'Sifl and Olly take calls from people that are trying to get video game advice.'),
    (4, 13): ('Motion Capture Demo', 'Sifl and Olly parody the technology behind the scenes of modern video game development.'),
    (4, 14): ('Pirates of Area 52', 'Sifl and Olly parody video games that take place in space, mainly focusing on the absurdity of fighting aliens while dealing with broken zero gravity stuff.'),
}
SIFL_OLLY_SHOW = "Sock puppets Sifl and Olly parody popular songs."

# The Tom Green Show (MTV, 1999-2000), Moviefone episode guide S1-S3. Comma-joined segment
# names -> " / ". No episode text (or an episode not listed) -> TOM_GREEN_SHOW.
TOM_GREEN = {
    (1, 1): ("The First Episode / Slut Mobile", "Host Tom Green buys condoms with ease, brings loose women home to meet the folks and visits with a cow."),
    (1, 2): ("Phil's Balls", "Tom challenges MTV's moral standards executive, invades an art gallery and tries to revive some sick pets."),
    (1, 3): ("Mustard Inspector", "Tom sees co-host Glenn Humplik's skin, examines the contents of a briefcase and goes on a date."),
    (1, 4): ("Sickly Man Magazine", "Tom tries to break a world record, becomes a magazine \"cover boy\" and solicits some tips from an actor."),
    (1, 5): ("Last Will and Testament / Tom Wopat", "Guest: Tom Wopat / Mall security / Tom interrupts a soccer game / Dead pigeon."),
    (1, 6): ("Spring Break Special", "On the MTV cruise to Cancun."),
    (1, 7): ("Glenn and Phil via Satellite", "Tom falls in love / Interview with a stinky microphone / Grocery shopping with a cow / Glenn via satellite."),
    (1, 8): ("Glenn's Red Carpet Treatment", "Glenn gets the red-carpet treatment / Tom makes an adult movie / Tom gets drunk / Glenn via satellite."),
    (1, 9): ("Parent Statues", "Tom's parents threaten to sue after he gives them two statues / Tom swims in porridge / Guest: Janeane Garofalo."),
    (1, 10): ("Swimming Across Lake Washington", None),
    (2, 1): ("Bum Leg / Driving the Audience Home", "Tom drives a scooter through a grocery store / Glenn's home movies."),
    (2, 2): ("Jr. Reporter", "Tom helps Seattle policemen make arrests / Tom interviews his parents."),
    (2, 3): ("The Extra Clips Show", "Screening leftover footage from the show's cutting room floor."),
    (2, 4): ("The Bahamas Special", None),
    (2, 5): ("Musical Special", None),
    (2, 6): ("Phil Is a Freak", None),
    (2, 7): ("Los Angeles / Burning of Canadian Flag", None),
    (2, 8): ("Fitness Show", None),
    (2, 9): ("The Las Vegas Special", "An avid skateboarder, Tom brings his unique humor to Las Vegas to hang out with Sports & Musical Festival athletes."),
    (2, 10): ("The UFO-Roswell Special", None),
    (2, 11): ("Best of Special", "The best of the program."),
    (3, 1): ("Date with Phil's Girlfriend", None),
    (3, 2): ("Bookshelf Across Golden Gate Bridge", None),
    (3, 3): ("Slaughter of Cardboard Audience", None),
    (3, 4): ("Monica Lewinsky Special", "Tom Green and former White House intern Monica Lewinsky pull various pranks in Ottawa."),
    (3, 5): ("Tom Soup", None),
    (3, 6): ("History Show", None),
    (3, 7): ("Old Clip Shows", None),
    (3, 8): ("The Cancer Special", None),
}
TOM_GREEN_SHOW = ("Presented like a talk show, this series is anything but. Host Tom Green, playing "
    "himself, pulls pranks on ordinary folks, films them and replays the footage with narration. His "
    "friends Glenn Humplik and Phil Giroux co-host.")
_TOM_GREEN_RE = re.compile(r"^(?:the\s+)?tom\s+green\s+show(?:\s*\((?:19|20)\d\d\))?$", re.I)

# The Ping Pong Club (1995), TMDB; two segments per episode. No episode text -> show synopsis.
PING_PONG_CLUB = {
    (1, 1): ('The Six School Boys / An Evil Plot', 'This episode introduces the members of the Ping Pong Club. The teacher in charge of the girls ping pong club tries to take over the boys training room.'),
    (1, 2): ('The Half-Baked Men / The Worms', 'The teacher of the girls ping pong club (Mr. Tachikawa) tricks the teacher of the boys club (Mr. Shibazaki) into giving the training room to the girls. The boys are not happy with this and fight back to reclaim the training room with some devious tricks of their own.'),
    (1, 3): ('The Maeno Germ / A Seductive Snob', 'The boys without a training room of their own, end up picking up trash in the schoolyard. Takeda and Kinoshita get invited to play with the girls but the other boys are left out. In the end Mr Tachikawa takes pity on them and lets the boys club play a match against the girl to win back their training room.'),
    (1, 4): ('The Purchase / Hot Summer', "After losing the game to win back their training room, the boys go about to find Mr. Tachikawa's weakness. After finding out that he has a crush on Miss Tachibana, the boys plan to make a sexy video of her so they can strike a deal with Mr. Tachikawa."),
    (1, 5): ('Training Camp / Curse of Takeda', 'A girl suddenly comes to the training room asking for Maeno. She tells him that she likes him but Izawa, jealous of Maeno, ruins any hope of a relationship. Maeno vows revenge on Izawa. The next time a girl comes to the training room asking for Izawa, Maeno is ready for some revenge.'),
    (1, 6): ('Sixty Years / Flaming Spirit', 'Mr Shibazaki get a new manager for the club. It turns out to be a girl that Takeda knows from his childhood, Kyoko Iwashita. A few days later they get the news that they have to play against the favorite in the coming championship. Kyoko thinks of a plan to motivate the club.'),
    (1, 7): ('Inachu Vs. / Sex Ticket', "The team discovers that Maeno has used the remainder of the club's new ping pong balls for a very non-ping-pong-related purpose. The team pools money to purchase new balls and uses paper-rock-scissors to select who will actually go and make the purchase. However, Izawa expresses concern as Maeno was the one randomly selected."),
    (1, 8): ('Love & Comedy: Part 1 / Love & Comedy: Part 2', "It's the height of summer, and very hot. The club decides to go for a swim in the school pool. The captain of the girls swimming team lets them in, but has ulterior motives."),
    (1, 9): ("First Love / Loser's Community", "The underfunded ping pong club was forced to join the baseball team's training camp last year, but ended up being ball boys. This year, Mr. Shibazaki tries to make amends by bringing the boys to an inn in the mountains for their training camp. The inn is owned by Mr. Shibazaki's friend, Mr. Uehara, who happens to be a monkey. However, the inn seems to have more facilities for baths than ping pong."),
    (1, 10): ('Dress Up Dolls / Ultra Tanabe', 'While at the inn, Takeda wakes up in the middle of the night from a nightmare only to come face to face with the ghost of a woman confuses Takeda with her former lover, Yaguchi. According to Uehara, Takeda is the spitting image of Yaguchi, a man who had intended to commit double suicide with the woman, but chickened out. Takeda decides to make a trip up the mountain and offer incense to the ghost.'),
    (1, 11): ('Winning the Lottery!: Part 1 / Winning the Lottery!: Part 2', 'The club decides to have some fun watching college girls at a public swimming pool when Mr. Shibazaki arrives on a bicycle and offers the boys a chance to play ping pong against "grown-up girls". The boys happily accept, but the Beauty Mamas are not quite the ping pong club the boys expected.'),
    (1, 12): ("Shibizaki's Plan / Survival", "The boys seem to have lost hope of winning their upcoming tournament, but Kyoko offers them an incentive they can't ignore. Reinvigorated, the boys practice harder than ever. But when Maeno plays poorly against Kyoko, who is just a ping pong beginner, Kyoko accuses him of dragging the rest of the team down. Humiliated, Maeno decides to enlist the help of Mrs. Kishimoto."),
    (1, 13): ('Friendship / Tsutomu', None),
    (1, 14): ('Saturday Hare / The Wimp', None),
    (1, 15): ('The Outcast / Shorty', None),
    (1, 16): ('Dr. Maeno: Part 1 / Dr. Maeno: Part 2', None),
    (1, 17): ('Find Happiness / Sheds His Skin', None),
    (1, 18): ('Partner?: Part 1 / Partner?: Part 2', None),
    (1, 19): ('The Unfortunates / May I Have It?', None),
    (1, 20): ('A River / Retirement', None),
    (1, 21): ('Loan King / Flaming Perverts', None),
    (1, 22): ('The Invasion / Into the Big Sky', None),
    (1, 23): ("I've Got Guts / A Dramatic Photo!", None),
    (1, 24): ('Fake Drunkard / Takeda Fondles', None),
    (1, 25): ('Wanted: Part 1 / Wanted: Part 2', None),
    (1, 26): ('Dandy Principal / The Drifters', None),
}
PING_PONG_CLUB_SHOW = ("Inaho Jr. High's Boys Ping Pong Club has only 6 members, the club minimum. Takeda is "
    "your average nice guy. Kinoshita is good looking and popular with girls. Unfortunately, the rest are "
    "branded as losers. Tanabe is too foreign, while Tanaka is petite and perverse. Maena and Izawa are truly "
    "deviant, and their crazed antics have earned the team some powerful enemies. In spite of their "
    "differences, the team needs to work together to retain their practice room and club status.")

# Radio Free Roscoe, Wikipedia list (absolute 1-52; feed = Canadian 2 x 26: S2 En = 26 + n)
RADIO_FREE_ROSCOE = {
    1: ('The Power of Radio', 'The members of the gang, who are just starting at Roscoe High, are introduced: Lily, a musician, Travis, a slightly odd but charming outcast, Ray, a class clown, and Robbie, an independent guy who stands up for his beliefs. Lily has written a song, but she doesn\'t know if she can stand up in front of a crowd to perform it. Ray tries out for the school play instead of soccer, and is worried about his father\'s reaction. Robbie and Travis both join Cougar Radio, but Travis soon finds that it\'s not "the voice of Roscoe High" and quits. Robbie soon does as well. They both have ideas for their own radio show, and they pull Lily and Ray along for the ride.'),
    2: ('On the Air', 'Lily, Ray, Robbie and Travis have marked their territory as Radio Free Roscoe. They have done a few shows, but just because something is on the radio, does it have true meaning? The gang will soon find out. When Travis puts them on-air without their knowledge, they will find that the true meaning of radio might not be what everyone thinks it is.'),
    3: ('About a Girl', "Lily starts attracting attention because she is hanging out with one of the most popular girls in school. She has been wearing dresses and flirting with cute guys. Ray seems to care greatly, with hidden meaning. When he tries to sabotage Lily's date with Lee Johns, Robbie and Travis are almost positive that Ray has stronger feelings about Lily than they thought."),
    4: ('Radio Wars', "When RFR is called lame by rival Kim Carlisle of Cougar Radio, it creates a predicament. As RFR retaliates with an imitation of Kim, this causes many other things. It brings out the name calling, the dirty tricks, Ray's sexuality and the lies. Kim does the unthinkable: she frames RFR for vandalism. The gang has to decide what's best for Radio Free Roscoe."),
    5: ('Clark Kent', "When Robbie's crush falls in love with his alter ego Question Mark, he has decisions to make. If he reveals his alter ego to her, his Radio Free Roscoe future might go down the drain."),
    6: ('I Am Question Mark', 'Has RFR pulled their last prank? When they air an embarrassing tape of Principal Waller as a teenager, Principal Waller makes it his personal goal to figure out who Question Mark is. Meanwhile, Lily tries to get Waller to change his mind about his ban on headphones.'),
    7: ('Political in Pink', 'Lily expresses her ideas for the school in an assembly. After that, everyone is raving for her to run for class president. When someone brings to her attention that she has never done anything to prove her responsibilities for the school, she realizes she needs to make some changes in her campaign. But this causes her to lose sight of everything she was fighting for in the first place.'),
    8: ('The Imposter', "Someone is posing as Smog. Will RFR have to reveal their secret identities to clear Smog's reputation? Travis is forced to prove his talents of the real Smog at an RFR warehouse party. Also, will Ray and Robbie be able to find dates to the warehouse party?"),
    9: ('Detention Redemption', "The whole Radio Free Roscoe group is thrown into after school detention. A problem arises that there will be nobody to cover for the gang. If no one is broadcasting at the station, Mr. Waller will suspect that they're the ones behind Radio Free Roscoe."),
    10: ('Crush Me', "When Lily's crush on her guitar teacher doesn't go the way she had hoped it to, she needs to find a way to relieve her depression that doesn't affect RFR."),
    11: ('My Pal Pronto', "The gang at RFR make a new radio show based on Ray's ongoing conflict with his father, which causes Ray to become a boarder in his own house. Will Ray enjoy his newfound freedom or will he give in to his father?"),
    12: ('Call of the Cougar', 'Ray and Travis both have opposing views of school spirit. The school team argues with Travis about him being "weird" and Travis almost hurts one of the players. Mr. Waller tells the player to not do anything and for Travis to "get in the spirit of things". Ray agrees to steal the mascot for the school team to prove his loyalty.'),
    13: ('Sports Ray-dio', 'Ray leaves RFR for rival station Cougar Radio, and discovers the price of fame, and subsequently, the freedom of anonymity.'),
    14: ('Count on Me', 'After breaking Lily\'s amp, Travis and Robbie need to find a way to replace it. Robbie takes a job at Mickey\'s taking inventory, and it gets worse: his partner is Kim Carlisle; but Robbie finds out that she isn\'t as bad as he had thought. In an effort to make his money, Travis creates an on-air auction, selling a bunch of "antiques" to the RFR listeners.'),
    15: ('Girl Talk Radio', 'Travis fills in for Lily at the station as a girl named "Miss Communication," and turns out to be a real crowd pleaser. Will Roscoe ever hear from Smog again? Meanwhile, with the help of Robbie, Ed and Ted are looking to dazzle the crowd at Mickey\'s with their new boy band, NTropy.'),
    16: ('Pig Marion', "In an effort to win Lily's affection, Ray challenges her to turn him into the perfect boyfriend. Lily reveals that he may be her perfect boyfriend. Also, in return for new equipment, RFR is forced to do advertisements for Radio Hut."),
    17: ('Written in the Stars', 'Travis and Audrey bond over their search for extraterrestrial life, which inspires Travis to create a radio serial that reflects his feelings for her.'),
    18: ('How to Lose a Girl', "Ray enlists Lily's radio show advice to help him get his obnoxious girlfriend to break up with him. When it doesn't work, they finally have to succumb to more drastic measures that bring Ray and Lily much closer. Also, Lily is jealous of Ray's girlfriend."),
    19: ('This Just In', 'Principal Waller goes a little crazy after starting his "Happy People, Happy Planet" campaign. It\'s up to the gang at RFR to restore everything at Henry Roscoe High to normal. Meanwhile, Lily enlists the help of physics geniuses, Ed and Ted, to help her pass her test.'),
    20: ('Gossip', "Rumors are flying when RFR reveals Principal Waller's crush on the English teacher. Will Waller's revenge possibly mean the end of RFR?"),
    21: ('Zen and the Art of Bicycle Maintenance', "After Robbie's bike is stolen, Ray will stop at nothing to catch the thief. Meanwhile, it's Travis's birthday, and Lily's going to help him celebrate, whether he wants to or not."),
    22: ('The Boxer', "Principal Waller is the substitute teacher for Ray and Travis' history class, and Travis intends to embarrass Waller's lack of history knowledge about the Boxer Rebellion. In an effort to help Kim, Robbie comes up with a new way to sell the unpopular Cougar Calendars."),
    23: ('The Bad Boy', 'Robbie is dismayed when Principal Waller assigns him to star in a video based on "the day in the life of a model student". How can Robbie be perceived as such a goody-goody when his alter ego is Question Mark? Robbie tries to change his reputation when he realizes that his partner on the project is an attractive, artsy and rebellious media student by the name of Sydney. Ray finds and then loses his lucky charm and goes on a bad luck streak.'),
    24: ('More Than a Single', 'Travis convinces Lily to let him produce one of her songs. Travis is really tough but Lily realizes that he is bringing out the best of her musical talents. The song is an instant hit in Roscoe but Lily freaks out when he airs and releases the single under her own name as opposed to Shady Lane. Robbie and Kim realize they have great chemistry when they debate issues against each other on Cougar Radio.'),
    25: ('The Awful Truth', 'Romance and relationships are abuzz at Henry Roscoe High. Lily tries desperately to talk to Travis about their "moment" together, but Travis isn\'t opening up, and the tension between Lily, Travis and Audrey is getting really thick. In the meantime Ray is trying to make up to Travis and Lily and continually apologizes for accusing them of secretly dating. Everything blows up on the air in a truth-telling session like never heard before.'),
    26: ('All or Nothing', 'The gang is reeling from secrets, betrayal, love and hurt feelings. Nobody but Question Mark wants to be at Radio Free Roscoe anymore. Like a lone wolf, Question Mark continues on his own trying to keep things together and hoping that everything will go back to way it was before it all fell apart. As RFR falls apart on the air, Principal Waller and Kim Carlisle come up with a plan that will take down Radio Free Roscoe once and for all.'),
    27: ('You Choose, You Lose', "Lily accepts Ray's invitation to dinner but decides that romance won't be in the cards. Meanwhile, a rumour about Kim and a ninth grader threatens to destroy her run of Cougar Radio."),
    28: ('A Class, a Grade, a Lifetime', "After burying the hatchet with Audrey, Lily reconsiders their friendship, while Ray and Travis dispute over the gentlemen's rules of pursuit."),
    29: ('One Steps Forward, Two Step Back', "Ray and Travis both try to be Lily's number-one fan. Lily enters an open mic contest but fears she will do badly. Meanwhile, Kim and Question Mark (Robbie) continue fighting with one another. Guest appearance by"),
    30: ('These Bossy Boots Are Made for Walking', "Robbie and Kim must work together on a dance but, much to their surprise, it's hard for them to decide on matters. Meanwhile, Lily tries to get an interview with The Pettit Project on RFR. Too bad Ray hogs the whole interview."),
    31: ('Scheming and Dreaming', "Robbie becomes disillusioned with River's mentoring and Travis uses dream analysis to convince Lily he's the man in her dreams."),
    32: ('Lie vs. Lie', "Ray is upset with Lily, when he realizes she's been lying to him. Robbie and Travis create their own web, as they try to keep the dynamic of RFR intact."),
    33: ('Bridget Over Troubled Water', "The new girl in school is from Travis' mysterious past, which leaves Ray looking for answers. Lily and Robbie are concerned that their friendship isn't what it used to be."),
    34: ("I'm with Cupid", 'Is Lily jealous of Bridget? Has Lily finally picked between the lifelong compadre Ray or the enigmatic Travis? All will be revealed when Lily has a little chat with Bridget about the relationship she and Travis have.'),
    35: ("You've Got E-Mail", "Ray is yet again attempting to win over Lily's heart. Will he win it over? Or will his heart end up being crushed? Meanwhile, Travis is writing an email to Bridget."),
    36: ('River Deep, Roscoe High', "With failing ratings, it may be the end of Cougar Radio and Kim's radio career... especially when Principal Waller puts hot guy River Pierce into the DJ seat. Meanwhile, Lily's become Ray and Travis' love shrink, making her feel completely left out of their lives."),
    37: ("Lil' and Grace", "Ray and Lily decide to set each other up with someone who will be perfect for the other, or could they be talking about each other? Meanwhile, Robbie is jealous of Travis's worldly experience."),
    38: ('Daddy Dearest', "Kim invites Robbie to dinner to meet her dad and at the dinner, River Pierce shows up. Lily is having trouble finding inspiration to write a song for the band's performance and when she does she accidentally remakes a band's old song."),
    39: ('There Will Be No Encore Tonight', 'Lily makes another attempt to express her feelings to Ray, Travis attempts to express his feelings to Bridget and Kim attempts to reveal her relationship with Robbie to the world.'),
    40: ('Unbreak My Heart', 'While Ray discovers that finding love is sometimes as easy as asking for it, Lily, Travis and Robbie each come to terms with their aching hearts.'),
    41: ("We'll Always Have Roscoe", 'Robbie comes to the harsh realization that sometimes love means letting go, while Travis and Lily come to discover that letting go is the only way to maintain their friendship.'),
    42: ('Musical Influences', 'Lily falls for a tortured musician named Jackson (played by'),
    43: ('Rah, Rah Revenge', 'After the Roscoe cheerleaders insult Lily and Parker, they team up with Travis to write a scathing song.'),
    44: ('On a Wingman and a Prayer', "While Robbie fights Lily's debut on Cougar Radio with the ever slippery River Pierce, Ray uses Travis' worldly background to secure his flailing social status."),
    45: ('The All-Nighter', 'Parker and Travis camp out while waiting in line for Trews tickets. Ray, Robbie, and Lily discover stuff from old sleepovers.'),
    46: ('In the Key of F', 'Lily gets an "F" on her songwriting project, while Robbie gets a "B", the opposite of what they were both expecting. Ray starts working at Mickey\'s to earn cash to spend on his girlfriend, Grace. Meanwhile, Travis and Parker go paintballing.'),
    47: ('Stand Up and Deliver', "While Ray discovers that there is such a thing as going too far when he slams his brother on stage for years of teasing, Lily gets jealous over Parker's new-found talent: songwriting."),
    48: ("In Charm's Way", "While Ray comes to the shocking realization that River Pierce has been using him to woo Lily, Robbie loses all his senses when he falls head-over-heels for The Oracle's hot editor, Blaire."),
    49: ('Truth or Conquests', "Rumors run wild when River accidentally sleeps over at Lily's house and Ray catches them in the act, inadvertently spreading gossip."),
    50: ('The Trews About Rock & Roll', "While No Man's Land rises to the top with a sweet gig opening for"),
    51: ('Dance Around the Truth', "Travis gets a call from Hong Kong and doesn't tell his friends what it was about, so they assume it was his ex-girlfriend. He acts like it was, and lets Parker believe that he is still in love with his ex because he thinks it will be easier on her if she hates him when he goes away, but eventually the truth comes out. He meets Parker and tells her there's only one girl he loves, her, but he's moving to Hong Kong."),
    52: ('The Last Dance', 'Everyone begins to plan their summer schedules, leaving the fate of their radio station uncertain.'),
}

# Teen Titans (2003) on Fizz: IMDb episode list S1-S5 (Taqi, Dec 2026), typos tidied; the Lost
# Episode (2005 web short) is S00 E00. TMDB's top hit for "Teen Titans" is Teen Titans Go!, so the
# show is also pinned to TMDB id 604 in SHOW_TMDB_OVERRIDES.
TEEN_TITANS = {
    (0, 0): ("The Lost Episode", "The Titans try to take down Punk Rocket as he creates chaos with his electric guitar."),
    (1, 1): ("Final Exam", "Slade hires the newest graduates of the H.I.V.E. to take on the Teen Titans."),
    (1, 2): ("Sisters", "Starfire's sister, Blackfire, comes to Earth. Weird alien robots start attacking Starfire, and it is up to the Teen Titans to protect one of their own, but things are not always what they appear to be."),
    (1, 3): ("Divide and Conquer", "Cinderblock breaks Plasmus out of jail and a fight divides some members of the team."),
    (1, 4): ("Forces of Nature", "Slade finds a pair of super powered brothers, and convinces them to use their powers for their own amusement, no matter the cost to others. The Titans show up and show them what really matters."),
    (1, 5): ("The Sum of His Parts", "Cyborg is frustrated when his limited battery charge allows a villain to escape. The mysterious robot, Fixit, might have the solution - if Cyborg is willing to pay the price."),
    (1, 6): ("Nevermore", "After an encounter with Dr. Light, Raven starts acting strangely. Cyborg and Beast Boy go into Raven's room and find themselves encountering several different versions of Raven."),
    (1, 7): ("Switched", "After an encounter with the Puppet King, Raven and Starfire switch bodies. Now they have to work together to rescue the boys."),
    (1, 8): ("Deep Six", "The Titans go after Trident, an undersea criminal, with the assistance of Aqualad."),
    (1, 9): ("Masks", "Robin is obsessed with finding Slade. Then a new criminal shows up: Red X. Red X goes on missions stealing equipment for Slade. The Titans try to stop Red X, but he seems to be one step ahead of the Titans."),
    (1, 10): ("Mad Mod", "Mad Mod captures the Titans and tries to brainwash them. The Titans are trapped in a weird virtual world. Can they find their way to the real world without being brainwashed?"),
    (1, 11): ("Apprentice: Part 1", "The Titans try to prevent Slade from detonating a bomb while Robin's hatred for Slade comes to a boiling point."),
    (1, 12): ("Apprentice: Part 2", "Faced with a grave threat against his friends, Robin is forced to be Slade's protégé while the team investigates their leader's unknown reasons."),
    (1, 13): ("Car Trouble", "Cyborg is in a chase around the city when various villains get their hands on his newly-built \"T-Car.\""),
    (2, 1): ("How Long Is Forever?", "Starfire is accidentally sucked into a wormhole that sends her 20 years into the future."),
    (2, 2): ("Every Dog Has His Day", "While taking the form of a dog, Beast Boy is mistaken for the lost dog of a lone alien."),
    (2, 3): ("Terra", "The Titans meet and befriend an insecure girl named Terra who has tremendous power."),
    (2, 4): ("Only Human", "Cyborg believes that his robotic limbs have their limit in strength. He gets a chance to prove it when it falls to him to rescue the rest of the Titans from an enemy robot."),
    (2, 5): ("Fear Itself", "After the Titans watch a horror movie, Raven refuses to admit that she's scared. Suddenly, weird things start happening in Titans Tower."),
    (2, 6): ("Date with Destiny", "Killer Moth has amassed a large force of insects. He'll destroy the city with them unless Robin takes his daughter to her dance."),
    (2, 7): ("Transformation", "Starfire's growing up and going through changes. She tries to disguise her appearance fearing her friends won't approve of her; when that fails, she tries to run away, but the Titans come after their friend."),
    (2, 8): ("Titan Rising", "Terra returns claiming to have more control over her powers. Slade unleashes giant drill worms to sink Titans Tower."),
    (2, 9): ("Winner Take All", "Robin, Beast Boy, and Cyborg compete in a \"Contest of Champions\" against other super powered males. The Grand Master promises the winner will receive a prize."),
    (2, 10): ("Betrayal", "Terra takes Beast Boy on a date just as Slade launches an attack on the Titans. Terra's loyalties are revealed."),
    (2, 11): ("Fractured", "Larry, Robin's double, from a different dimension arrives and causes havoc."),
    (2, 12): ("Aftershock: Part 1", "Slade and Terra attack the city. The Titans try to stop them, but Terra knows their strengths and weaknesses."),
    (2, 13): ("Aftershock: Part 2", "While Terra begins to subconsciously reconsider her betrayal of the Titans and her alliance with Slade, the disillusioned team regroups to counter attack."),
    (3, 1): ("Deception", "When the Titans find out Brother Blood has an academy for young super villains, Cyborg goes undercover to find out more about the operation."),
    (3, 2): ("X", "Someone has stolen the Red X suit and is planning on powering it up. Can Robin stop his own creation?"),
    (3, 3): ("Betrothed", "Starfire heads back to her home planet for her marriage. The Titans follow her."),
    (3, 4): ("Crash", "When Cyborg becomes infected by a computer virus, the Titans turn to Gizmo for assistance."),
    (3, 5): ("Haunted", "The Titans set out to stop Slade, who has mysteriously returned. The main problem: Robin is the only one who can see him."),
    (3, 6): ("Spellbound", "Raven becomes obsessed with helping to free an ancient magician trapped in a spell book."),
    (3, 7): ("Revolution", "Mad Mod has taken Robin's youth for his own and has hypnotized the whole country into thinking that the American Revolution never happened."),
    (3, 8): ("Wavelength", "Aqualad asks the Titans for help when Brother Blood creates a new underwater fortress using Cyborg's technology. Cyborg takes it personally."),
    (3, 9): ("The Beast Within", "Beast Boy takes flack about not being tough enough. Exposure to some chemicals sparks a change in him, but maybe not for the better."),
    (3, 10): ("Can I Keep Him?", "Beast Boy has been secretly keeping one of Killer Moth's insects as a pet and asks Starfire to help hide him from the others. But Starfire becomes too attached."),
    (3, 11): ("Bunny Raven or How to Make a Titanimal Disappear", "Raven and the Titans are sucked into Mumbo's hat, where they play by his rules."),
    (3, 12): ("Titans East: Part 1", "Aqualad, Bumblebee, Speedy, and Mas y Menos make up Titans East. They ask Cyborg for assistance in taking down Brother Blood."),
    (3, 13): ("Titans East: Part 2", "Cyborg calls the Titans for help when Brother Blood turns Titans East against him."),
    (4, 1): ("Don't Touch That Dial", "When Control Freak transports himself into the television, the Titans must follow him through 500 channels of danger."),
    (4, 2): ("The Quest", "After failing to beat a skilled martial artist criminal, Robin goes on a quest to find the \"True Master\" to improve his skills."),
    (4, 3): ("Birthmark", "The Titans try to figure out why Raven despises her birthday while Slade mysteriously returns from the dead."),
    (4, 4): ("Cyborg the Barbarian", "Cyborg gets transported into the past. With no way to recharge his cybernetic parts, he must learn to adapt to his new situation."),
    (4, 5): ("Employee of the Month", "Beast Boy wants a moped, but can't afford one. So he gets a job at a fast food restaurant and stumbles on to an alien plot."),
    (4, 6): ("Troq", "The Titans team up with an alien hero to fight a mechanical menace, but fail to notice his prejudice towards Starfire."),
    (4, 7): ("The Prophecy", "Slade returns and forces Raven to admit her role in the coming apocalypse to her friends."),
    (4, 8): ("Stranded", "The Titans go to a space station and get attacked by a monster. Their ship gets damaged and the Titans find themselves separated and stranded on a planet."),
    (4, 9): ("Overdrive", "The Titans battle a thief who can duplicate himself. Cyborg upgrades his system with a faster processor."),
    (4, 10): ("Mother Mae-Eye", "The Titans come under the spell of Mother Mae-Eye, who only wants to take care of them... forever."),
    (4, 11): ("The End: Part 1", "The end of the world has come. The Titans try to keep Raven from opening the portal to release Trigon."),
    (4, 12): ("The End: Part 2", "Slade teams up with Robin to find Raven while the rest of the Titans distract Trigon."),
    (4, 13): ("The End: Part 3", "Cyborg, Starfire, and Beast Boy fight Trigon to give Robin time to locate Raven. Robin finds an unexpected ally in his quest. Even when they find Raven, she's been changed. Will she have the power to stop Trigon?"),
    (5, 1): ("Homecoming: Part 1", "The Titans receive a distress call from Beast Boy's former team, the Doom Patrol."),
    (5, 2): ("Homecoming: Part 2", "Beast Boy joins the Doom Patrol in trying to stop the Brain's quantum generator."),
    (5, 3): ("Trust", "Madam Rouge tries to gain Hotspot's trust in order to snag his Titans communicator."),
    (5, 4): ("For Real", "Control Freak attempts to get revenge on the Titans. Unfortunately the Titans are out of town and left Titans East in charge."),
    (5, 5): ("Snowblind", "The Titans get a distress call from Russia. They encounter Red Star, a super powered outcast and a creature that thrives on radiation."),
    (5, 6): ("Kole", "While pursuing Dr. Light, the Titans stumble across a prehistoric jungle in the middle of the arctic. They make friends with a young girl named Kole and her friend Gnarrk."),
    (5, 7): ("Hide and Seek", "Raven is forced to babysit three super-powered infants while she takes them to a safe place from the Brotherhood of Evil. Unfortunately, Monsieur Mallah is in pursuit."),
    (5, 8): ("Lightspeed", "To impress the Brotherhood of Evil, the H.I.V.E. Five attempt to deal with their new opponent, Kid Flash."),
    (5, 9): ("Revved Up", "A thief manages to steal Robin's personal briefcase. He challenges the Titans to a race. Whoever wins the race gets to keep the briefcase."),
    (5, 10): ("Go", "Gordanian slavers transport Starfire toward their home world. She escapes and causes havoc on Earth, and Robin and other young heroes arrive to stop her. The origin of the Titans."),
    (5, 11): ("Calling All Titans", "By using the Titans communicator, the Brotherhood of Evil tracks down all of the Titans around the world."),
    (5, 12): ("Titans Together", "The Brain and his army have managed to capture or neutralize many Titans and their honorary members. Beast Boy leads the few remaining honorary members in a desperate attempt to free the captives and stop The Brain once and for all."),
    (5, 13): ("Things Change", "Terra is back but she doesn't seem to remember anything. Beast Boy becomes obsessed with helping her."),
}

# Totally Spies! on Fizz: IMDb episode list S1-S7 (Taqi, Dec 2026; IMDb = air order, which the feed's
# numbers follow; TMDB's names run one behind and its S2 E10+ texts are wrong). Tidied: quotes, WOOHP,
# typos, ': Part N'. "--" and spaced " - " are handled later by _tidy_text / _em_dash.
TOTALLY_SPIES = {
    (1, 1): ("A Thing for Musicians",
        "The spies go undercover as the opening band on overnight pop-sensation Ricky Mathis' world tour in order to investigate what's making his fans act so strange. They eventually discover that Ricky's fans are being hypnotized by his music -- music that Sebastian (a bitter, ex-guitar playing record exec) has engineered in order to create an army of lyric-following zombies."),
    (1, 2): ("The New Jerry",
        "The girls arrive at WOOHP to find that Jerry has retired. In his place is Mac Smit -- a handsome, charismatic, intelligent, cool, thirty-something who Sam develops a bit of a crush on. When strange things start to happen (the credit card Mac gave them turns evil, the car he lent them explodes) the girls deduce that someone is after Mac."),
    (1, 3): ("The Get Away",
        "Experiencing burn out and fatigue from their incessant spy missions, the girls are pleasantly surprised when Jerry sends them on vacation to Hawaii. Unfortunately, when the girls arrive at their vacation destination, they immediately become embroiled in a mystery involving the disappearance of volcano researchers on the island."),
    (1, 4): ("Stuck in the Middle Ages with You",
        "The spies chase a villain back into the past to stop him from using modern technology to change history."),
    (1, 5): ("Child's Play",
        "An evil toy maker dispatches his mind controlling toys to adults of the world to turn them into children."),
    (1, 6): ("The Eraser",
        "The girls head off to Bora Bora to investigate the strange \"blob creatures\" that have emerged from the ocean and literally sucked the memory out of the heads of the world's top ten scientists."),
    (1, 7): ("The Fugitives",
        "The spies show up at WOOHP for what they assume will be another standard mission, but are shocked when they are shown surveillance footage of themselves robbing a bank! WOOHP agents take the girls into custody and incarcerate them in a state-of-the-art holding cell."),
    (1, 8): ("Abductions",
        "The spies are on the trail of a villain who is abducting the greatest minds of the world. The spies make the connection that the people being abducted are experts in the same subjects that their tests at school are based on."),
    (1, 9): ("Model Citizens",
        "The spies are sent on a mission to investigate a rash of model abductions. Clues lead the girls to a sinister international modeling agency run by an evil woman who has created a frightening, high-tech device that extracts the \"perfect features\" from its subjects -- exchanging them with unattractive features from her less-than-perfect models."),
    (1, 10): ("Spy Gladiators",
        "The spies enter a \"Survivor\" type game show to investigate missing contestants. They quickly find out that the show's \"simulated\" combat is anything but simulated."),
    (1, 11): ("Silicon Valley Girls",
        "A computer geek turns his mega-computer against those who have wronged him. It's up to the spies to stop the computer before it carries out plans for mass destruction."),
    (1, 12): ("Queen for a Day",
        "The girls travel to the African Nation of Lyrobia to investigate a strange kidnapping attempt against that country's Queen Tassara -- a kidnapping attempt with an anti-gravity ray!"),
    (1, 13): ("Shrinking",
        "In the world mysteriously began disappearing monuments and works of art - they are reduced in size, and sometimes even with people. Spies need to find out who is doing it."),
    (1, 14): ("Aliens",
        "Spies try to find out who is engaged in kidnapping. And suddenly they find the captured alien spacecraft, and a new friend helps them to rescue Sam, Clover and captured aliens."),
    (1, 15): ("Wild Style",
        "The world began to disappear cruise liners. Spies need to find out who is behind this. With the help of a strange tunnel, they arrived on the island, where the girls attacked the strange beasts."),
    (1, 16): ("Black Widows",
        "Spies sent to the support team search mission \"Bees.\" At one competition they notice command \"Black Widow,\" which stands with the same number as the \"Bees.\""),
    (1, 17): ("Spies vs. Spies",
        "Jerry no longer requires the services of spies as to work out the last spy who disappeared seven years ago. But soon the girls discover that the old spies are up to something."),
    (1, 18): ("Evil Boyfriend",
        "Sam is in love and holds the object of love all the time. But he only uses her love to learn invisibility formula, then to arrange the kidnapping of the president. While Sam communicates with her boyfriend her friends bored by her and their friendship is held by a thread."),
    (1, 19): ("Game Girls",
        "All across the globe, a strange blue flash makes top athletes disappear in broad daylight. The spies discover that the athletes are downloaded into a sinister computer game as highly realistic characters."),
    (1, 20): ("A Spy Is Born: Part 1",
        "The producer is engaged in theft of stars. He wants to take them in his film on a desert island, which placed traps at every turn. Alex pretends to be an actress and tries to free prisoners actors."),
    (1, 21): ("Passion Patties",
        "A sinister cookie manufacturer creates a highly addictive cookie which makes all who eat it severely overweight."),
    (1, 22): ("Soul Collector",
        "In one of the American schools is something strange. Students of this institution invariably became winners of a variety of events, and then suddenly for unknown reasons, they demonstrate exactly the opposite results. The girls will be reincarnated as a history teacher, trainer and chef, to infiltrate the school and find out the causes of what is happening."),
    (1, 23): ("Malled",
        "Stores are beginning to be attacked strange people who hate buyers. Spy travel to a mysterious island to find out who is behind this."),
    (1, 24): ("Do You Believe in Magic?",
        "With the auction stolen valuable antiques. Spies will know who is behind this. But in the course of the mission, they are faced with a kind of magician, who sought to return belonging to himself."),
    (1, 25): ("Ice Man Cometh",
        "The world comes the ice age, and people are freezing. Spy urgent need to find out who decided to destroy all of humanity."),
    (1, 26): ("Man or Machine",
        "The spies are sent on a mission to observe the strange behaviours of world leaders who start to make wrong decisions. In the subplot, Alex and Clover say that Sam is too serious and not funny."),
    (2, 1): ("Starstruck",
        "When the spies find out that Tad Baily, one of their favorite soap opera stars, is missing - they freak! They call Jerry and demand to be WOOHPed. Jerry, of course, tells them that finding Tad hardly qualifies as an international crisis, let alone a WOOHP mission. \"Look, Jerry -- we've done a lot for you in the past, now it's time for you to do your part.\" Jerry reluctantly agrees to let the girls use WOOHP resources to find the soap star. Investigation of the soap set suggests that Tad was abducted -- possibly by international spies! The girls follow a trail of clues which takes them around the globe. Ultimately, the villain turns out to be an obsessed fan who has confused fantasy with reality. She abducted Tad to help him defeat his arch-nemesis on the soap show. In a b-story, Clover gets an agent to help launch her acting career."),
    (2, 2): ("I Want My Mummy",
        "The spies travel to Egypt to investigate strange occurrences at a pyramid. They unravel an evil archaeologist's plot to resurrect an ancient Egyptian curse that would give the man eternal power as well as the ability to summon mummies as his minions. In a b-story, Clover \"finds\" Mandy's prized diamond ring and struggles with the dilemma of whether or not to give it back."),
    (2, 3): ("Evil Hair Salon",
        "The girls investigate an evil hair salon owner that is using a \"special formula\" to grow her clients' hair to massive proportions (in order to make fabulous wigs). The only problem is, the formula is sucking the life out of the customers in the process. In a b-story, the girls try and plan a surprise birthday party for Jerry."),
    (2, 4): ("The Yuck Factor",
        "An evil villain shrinks himself down to microscopic size and enters Jerry's body, controlling his brain and forcing him to do evil things."),
    (2, 5): ("It's How You Play the Game",
        "When the team from tropical Zanzibar begins sweeping the winter Olympics, the girls are sent in to investigate. What they discover is an evil coach who's engineering super-athletes by injecting dangerous, performance enhancing hormones into their bodies! Can the girls stop him and save the Zanzibar athletes before they \"break down?\" In a b-story, the girls fight over a dreamy new boy at school named David."),
    (2, 6): ("Here Comes the Sun",
        "The spies investigate a former beach bunny beauty queen who devises a device which selectively intensifies the sun's rays on certain parts of the world - thereby, subjecting those people to severe heat and sun. The villain then sells her 2000 SPF sun block to those affected. In a b-story, Mandy and Clover compete to be the object of David's new art exhibit."),
    (2, 7): ("Green with N.V.",
        "When men all over the world abruptly and unexpectedly leave their wives, the spies are called in to investigate. What they discover is Possession, a new French perfume created by Natalie Valentine. The perfume's secret ingredient? Natalie Valentine's pheromones. Rejected as a teen, N.V.'s seeking revenge by making every man in the universe worship her. Can the spies stop her before she crop-dusts the world with her \"possessive\" scent? In a b-story, each of the girls secretly ask David to a Sadie Hawkins dance -- even though they vowed not to."),
    (2, 8): ("Boy Bands Will Be Boy Bands",
        "The Spies investigate the hottest new pop band, Teensicle, when several band members begin to mysteriously disappear. When the band members resurface seemingly safe and sound, the spies detect strange changes in their personalities. It turns out a group of washed up pop stars are stealing the current pop stars faces in order to revive the has-been's careers. In a b-story, Mandy gets a \"cool\" tattoo and claims that Alex isn't cool enough to attend her pool party. Alex wrestles with the dilemma of whether or not to get a tattoo so that she will be perceived as cool."),
    (2, 9): ("I, Dude",
        "When tsunamis begin to wipe out tourist spots/resort areas all over the world, WOOHP sends in the spies. What they discover is that the tsunamis are man-made - an evil plot by ex-surfer Frankie Dude to restore the beaches to their natural state and original \"surfability.\" In a b-story, Sam goes on a hunger strike to protest the school cafeteria's firing of lunch lady Mrs. Muckle in favor of an automated system. Really, she just wants to impress David."),
    (2, 10): ("Mommies Dearest",
        "It's Mother's Day and the spies decide to take their moms to an exclusive spa to celebrate. Once they get there, however, the girls notice that their moms have begun to act quite strangely. In fact, it quickly becomes apparent to the spies that their moms are trying to kill them. It turns out that their moms are being controlled by the spies' old foe, Tim Scam. Can the girls stop Scam and save their mommies in time to enjoy some spa time? In a b-story, Jerry goes to England to spend Mother's Day with his mum."),
    (2, 11): ("Zooney World",
        "When the children of the world start to disappear, the spies uncover a sinister television show and a host who is training the children to take over the adult world. In a b-story, Clover somehow has to complete her mission while being grounded to her bedroom."),
    (2, 12): ("First Brat",
        "The girls are assigned babysitting duty at the White House for the President's 11-year-old daughter, Madison. At first Madison seems to be a perfect angel, but, as soon as her dad is out of sight, she turns into a major brat. The spies wish the \"First Brat\" would disappear - until she actually does! Can they save Madison from kidnappers and get her back to the White House before the President comes home? In a b-story, Jerry goes on a fishing trip with the President and vies for a new job at the White House."),
    (2, 13): ("W.O.W.",
        "Ariel is the leader of W.O.W. - \"Women of Wrestling,\" a vicious wrestling troop made up of a race of ancient, deadly, tall, and strong warriors! Armed with the \"Amulet of Sisterhood,\" which contains a very old and powerful stone from the early days of the world, Ariel plans to enlarge her army of female warriors to take over the world. In a B-story Clover goes to great lengths to join a boys-only club only to find out the club is dedicated to worshiping Mandy."),
    (2, 14): ("Stark Raving Mad",
        "The spies' old nemesis, Mr. Sebastian, is holding extreme underground raves in Beverly Hills. At the raves, his specially engineered music is inciting the ravers to destroy whatever venue they are having the rave in or at. It turns out Sebastian is targeting all the places the spies hold near and dear - the mall, museum, their school. In a B-story Alex breaks a mirror and is convinced she's cursed."),
    (2, 15): ("S.P.I.",
        "A new agency of super spies who call themselves SPI (Super Protection International) keep beating Sam, Alex, and Clover to the scene of major international crimes. Each time, the members of SPI save the day just as the Spies arrive. They take all the credit and are getting a lot of publicity. The public loves them. WOOHP is forced to shut down. Eventually, Sam discovers that the bad guys, who SPI captures, and the events they have been saving the world from, have been caused by none other than... SPI!!! Sam, Alex and Clover must figure out how to stop them, and in the end, it's a face to face show down of WOOHP vs. SPI. In a b-story, Alex and Clover try to get jobs at a new, exclusive mall store called Chic Boutique."),
    (2, 16): ("Animal World",
        "A sinister zoologist, appalled by the world's treatment of zoo animals, devises a scheme to increase animal intelligence in hopes of making them the dominant species of the world. It's up to the spies to stop the villain and the animals before they put all humans in cages. In a B-story Clover finally lands a date David only to find it conflicts with the WOOHP company picnic."),
    (2, 17): ("Nature Nightmare",
        "The spies are sent into the woods to investigate a missing film crew only to find that an evil botanist has engineered giant, intelligent, venus flytrap-like trees that feed on humans. The girls must battle the evil trees and free the missing people from their pods before they're \"digested!\" In a B-story, Clover tries to prove she's not high maintenance to impress an extreme sport boy."),
    (2, 18): ("Alex Quits",
        "When Alex screws up on several WOOHP missions, she begins to seriously doubt her spying abilities. Then, when Jerry introduces the girls to Britney -- a pretty, smart, sweet, spy-in-training who's been assigned to help them on their next mission -- Alex only feels worse. In fact, she thinks she's on the verge of being replaced. When she screws up again and lets a villain (who's invented a device that literally slows people down) escape, she decides to quit WOOHP altogether. In a b-story, Alex does an extra credit project for science class (about molecules) that helps her stop the bad guy, save her girlfriends and gain her confidence back."),
    (2, 19): ("Totally Switched",
        "The spies are sent to England to investigate abrupt (and very strange) changes in important people's personalities. What they discover is that an evil psychiatrist, Dr. Gray, is \"switching\" the personalities of his patients so that they can stop complaining and learn to \"walk in each others\" shoes.' Can they stop him before he \"switches\" the personality of the President of the United States with that of a rodeo clown? In a b-story, Clover wins a guest VJ spot on the Z-Channel alongside teen hearthrob Anson Carter... and Jerry finds out he's going to be knighted by the Queen of England. Of course, their personalities are \"switched\" by the evil doctor, making their shining moments a little... awkward."),
    (2, 20): ("Ski Trip",
        "The spies' class ski trip turns into a disaster when Mandy ends up being the girls' roommate. To make matters worse, an old nemesis, Dr. Gelee, from the \"Ice Man Commeth\" episode, breaks out of jail and tries to do the spies in. When Gelee accidentally abducts Mandy (thinking she was Clover) it's up to the spies to put their personal feelings for Mandy aside and save her life as well as their own vacation."),
    (2, 21): ("The Elevator",
        "The spies are called away from a movie date-night at the mall to stop an intruder at the nearby Internal Office Of Information. When they attempt to stop the bad guy from stealing important government documents, he tricks them into following him into the building's elevator - then he promptly escapes out the roof hatch and cuts the elevator's cable, leaving the spies in quite the precarious situation. With no compowders, no gadgets and no hope, the spies prepare for their demise, reminiscing about their days as WOOHP agents. In a b-story, Clover cons Alex and Sam into going on a triple date with her. Alex and Sam are less than thrilled when they discover that Clover gets to date quarterback-cutie Duncan Marcus, but they're stuck with his two dorky brothers - Drew Marcus and Marcus Marcus."),
    (2, 22): ("Matchmaker",
        "When mysterious new computerized dating booths start to show up at various hangouts around Beverly Hills, Sam and Alex think it might be a fun way to find dates for the upcoming school dance. But when Sam and Alex (as well as most of the other girls at Beverly High) start to go overboard and devote themselves entirely to their new computerized soul mates, it's up to Clover to investigate. It turns out that a young man with the ability to change his appearance is dating all of the girls who used his dating booths. Clover takes it upon herself to expose the culprit and save her friends from broken hearts."),
    (2, 23): ("Brain Drain",
        "Sam wins a spot on the hot new game show, \"The Main Brain.\" The girls blame her easy defeat on stage fright - that is, until the following day, when Sam begins to lose her memory. Investigation by Alex and Clover reveals that game show host Wink Weatherdale is stealing his contestants brainpower and putting it into the mind of his waitress-girlfriend, Margie so that they can dominate the airwaves and eventually the world. Can the girls get Sam's brainpower back before she becomes a total vegetable? In a b-story, Sam tutors a science-class hunk named Zack."),
    (2, 24): ("Fashion Faux Pas",
        "Fashion designer Helga Von Guggen (from \"Wild Style\") is back -- and this time she wants revenge. With \"Mystique,\" her new line of hip clothing, she plans on \"squeezing\" her way back to the top of the fashion industry heap - literally. You see, her form-fitting duds are rigged to \"suck the life\" out of anyone who dares to wear them - including Alex, Sam and Clover. Can they free themselves from their \"killer outfits\" and stop Helga before she takes out fashion victims around the world? In a b-story, Sam becomes dependant on her mall psychic buddy, Tiresias."),
    (2, 25): ("Toying Around",
        "A high-tech toy manufacturer uses military microchips to make his action figure toys more realistic. Unintentionally the toys start to think for themselves and are bent on world domination. In a B-story, Clover gets a new boy toy who caters to her every whim."),
    (2, 26): ("A Spy Is Born: Part 2",
        "The evil filmmaker Lumiere kidnaps Alex and forces Clover and Sam to star in his new spy movie if they ever want to see her alive again. Sam and Clover must unravel a series of clues and dodge danger while Lumiere films them. In the b-story, Sam tries to uncover the mystery of her \"secret admirer.\""),
    (3, 1): ("Physics 101 Much?",
        "Sam, Clover and Alex begin gathering intelligence in an attempt to track down a mysterious thief who has been stealing high-tech gadgetry."),
    (3, 2): ("Freaky Circus Much?",
        "When people in the Toronto area are suddenly reported missing, Jerry puts the girls on the case. Their investigation leads them to a strange new traveling circus - a circus filled with all kinds of extraordinary things."),
    (3, 3): ("Computer Creep Much?",
        "An evil computer software designer -- think Bill Gates, but not quite so evil, has developed a computer virus that turns anyone exposed to it into loyal, zombified followers."),
    (3, 4): ("Space Much?",
        "The spies are sent to investigate the unusual fall of very large, very fast meteorites around the world."),
    (3, 5): ("Evil Coffee Shop Much?",
        "Das Coffeehaus, a brand new, coffee chain, opens its doors. When patrons are suddenly reported missing, Jerry sends the girls to investigate, where they find out the owner's plot is to flood Vancouver with coffee."),
    (3, 6): ("Forward to the Past",
        "When the spies can't find the WOOHP building, they discover that a villain has traveled back in time to persuade a young Jerry to team up with him to start a different kind of WOOHP - the World Organization Of Hurting People."),
    (3, 7): ("Planet of the Hunks",
        "A rich and powerful princess (that's \"princess\" in the \"spoiled-brat\" way, not in the \"royal\" way) is abducting hunky men (top athletes, models, etc.) from around the world to keep in her \"human zoo\" for her own amusement."),
    (3, 8): ("Morphing Is Soooo 1987",
        "A former villain that the spies once thwarted, Tim Scam, is bent on getting revenge against them. To carry out his plan, he's built a \"morphing robot\" (think T-2), that can effortlessly take on the appearance of any living human."),
    (3, 9): ("The Incredible Bulk",
        "When serious exercise aficionados the world over start behaving strangely (i.e., they grow enormous muscles, strangely colored skin, super-human strength and seriously uncontrollable tempers), Jerry puts the girls on the case."),
    (3, 10): ("Super Nerd Much?",
        "Arnold accidentally comes into possession of a magic stone that siphons peoples' coolness (turning them into total nerds) and turns Arnold into a total hottie."),
    (3, 11): ("Dental? More Like Mental",
        "A bitter formerly world-renown dentist is bent on revenge against those who destroyed his practice. Armed with bizarre dental equipment, he turns his victims into dental disasters - including the spies. In a B-story, Mandy goes broke."),
    (3, 12): ("Escape from Woohp Island",
        "When Jerry WOOHPs the girls right in the middle of a homegrown mani-pedi, they know it must be serious... and it is. Jerry informs the spies that fellow teen spy hottie Britney has crashed in a WOOHP chopper on a remote island in the middle of the ocean."),
    (3, 13): ("Scam Camp Much?",
        "The spies investigate a strange affliction where numerous talented teens (dancers, skateboarders, singers, etc.) mysteriously have lost their abilities. The spies trace the phenomenon to a talent camp, where teens go to further hone their skills."),
    (3, 14): ("Evil G.L.A.D.I.S. Much?",
        "It's X-Mas time and WOOHP is hosting its annual holiday party. The girls are seriously bummed because, like all WOOHP parties, it's a mandatory event - and even more boring than expected. But, like all things WOOHP, the boredom doesn't last long."),
    (3, 15): ("Super Agent Much?",
        "When Sam and Alex notice that Clover isn't pulling her weight on missions, they confront her about it. \"Can I help it if my very full social life happens to spill into my spy life?\""),
    (3, 16): ("Evil Airlines Much?",
        "When a brand new, super-chic, super-fast airlines debuts (think Concord only waaay cooler), Clover is totally stoked - because she just won a contest to fly on the plane's maiden voyage!!!"),
    (3, 17): ("Creepy Crawly Much?",
        "When secret government installations are being invaded by mysterious unseen forces, the spies are sent to investigate."),
    (3, 18): ("Truth or Scare",
        "At school, the spies, thanks to Mandy, get roped into playing the latest game, \"Reality or Risk\" (a variation of the classic \"Truth or Dare\"). When Alex chooses \"reality,\" she's asked to reveal who her best friend is."),
    (3, 19): ("Feng Shui Is Like Sooo Passe",
        "The girls arrive at WOOHP to find things looking, well, different... pleasant... calming. Then Jerry reveals that it's all thanks to YinYang, WOOHP's brand new Feng Shui guru!"),
    (3, 20): ("Evil Valentine's Day",
        "The girls are shocked when Jerry WOOHPs them and announces that he's getting married! Married!?! Hel-lo, the girls didn't even know Jerry was dating anyone!"),
    (3, 21): ("Halloween Is, Like, So Pagan",
        "Clover is stuck babysitting Chucky, the obnoxious son of her Mom's best friend, on Halloween night, but luckily she's able to rope Sam and Alex into hanging out with her so it won't be such a drag."),
    (3, 22): ("Power Yoga Much?",
        "A hot new yoga instructor is gaining popularity, along with hordes of intensely committed followers. As this almost cult-like group tries to recruit more followers through the use of force, the spies are put on the case."),
    (3, 23): ("Head Shrinker Much?",
        "A villain who wants to be the most evolved, advanced person on the face of the planet invents a crazy device which physically shrinks peoples' brains, causing them to regress to a more primitive state. Essentially, he's turning everyone into cave men."),
    (3, 24): ("Evil Promotion: Part 1",
        "Jerry summons the girls and (after explaining that his mum is coming to visit) informs them that they're being promoted! They shall officially leave their junior spies days behind them and join the ranks of WOOHP's most elite secret agents, which means more danger, more responsibility and more missions!"),
    (3, 25): ("Evil Promotion: Part 2",
        "The girls find themselves between a rock and a hard place. There's no way they're taking out Jerry... and at the same time, they've got to save Dean. And to make matters worse, Terence is watching their every move!"),
    (3, 26): ("Evil Promotion: Part 3",
        "The girls uncover the identity of their savior, Jerry! The foursome redouble their efforts to stop Terence and his evil plot... but what is his plot and what is the Spy Droid Project?"),
    (4, 1): ("The Dream Teens",
        "Terrence other villains organized community that was named L.U.ZH.A. Clover and Mendi can not decide - whose place the photo on the cover of the magazine. Both girls went out beautifully, so their images are combined into a single photo."),
    (4, 2): ("Futureshock!",
        "With the help of a time machine built Dzherry, spies are in the future, where the world is ruled by Mendi. Mendi nail breaks in training. David invited her to participate in a TV show, and she agrees."),
    (4, 3): ("I Hate the Eighties",
        "Gas Boogie his weapon back in the eighties residents. Spy can only hope for Dzherry because they have kids."),
    (4, 4): ("The O.P.",
        "Spies had an accident next to the O.P, decided to look for help in the city. But suddenly they discover that the inhabitants of O.P. very strange behave. Clover decides to find a guy using electronic a matchmaker."),
    (4, 5): ("Alex Gets Schooled",
        "Alex is sent to Dorsal Academy in England after getting all Fs in her report card when it was inadvertently switched with Mandy's report card, only to find out that the principal plans to turns everyone into dolphins! After Sam and Clover have rescued Alex, it's revealed that Alex's grades were really As and Bs and the person who got all Fs was Mandy! In the b-story, Jerry moves to spies' house when the bugs attacked his house. Villain: Principal Sharminston."),
    (4, 6): ("Mime Your Own Business",
        "A mime plans to turn everyone into silent mimes with his accordion after a failed performance in order to get revenge, another way to stop Alex from telling Sam & Clover's secrets! In the b-story, Sam and Clover are mad because Alex tells their secrets. Villain: Jazz Hands."),
    (4, 7): ("Attack of the 50 Foot Mandy",
        "It's that magical time of year again - time to crown the new Miss Beverly Hills. Among this year's hopeful contestants are Mandy and Clover. In order to get that extra winning edge, both Mandy and Clover unwittingly decide to get a special full-body makeover that promises to make their hair, smiles, eyes and even their attitudes bigger. But as they are getting their treatment, a shadowy figure sneaks into the spa and puts a microchip into Mandy's machine. At first, Mandy is pleased with the results of her treatment which seems to have worked better than Clover's. She doesn't realize it at first, but as she gets larger and larger, she can't deny what's happening to her. As the spies start to investigate a rash of disappearances among Miss Beverly Hills contestants, they find out that Mandy, who has now grown nearly fifty feet tall, is behind the crimes! They also discover that along with becoming bigger physically, Mandy's meanness has also become magnified--and in an effort to win the competition, she decided to take out the other contestants. It's revealed the shadowy figure is Smalls! The spies save the contestants and Mandy attacks the spies. Smalls arrives and turns Clover into a giantess. As Clover and Mandy are fighting, Sam and Alex defeat Smalls and return Clover and Mandy to their normal size. In a b-story, Clover tries out an entire litany of ridiculous talents to find something she's good at so she can win the talent portion of the Miss Beverly Hills competition. Villain: Mandy (Diminutive Smalls)."),
    (4, 8): ("Evil Jerry",
        "Tim Scam sends Jerry his favorite chocolate containing Terence's DNA to turn him evil! It's up to spies to save the day. At the end of episode Helga Von Guggen, Tim Scam, and Myrna Beesbottom were arrested. In the b-story, Mandy and her cronies create the spy club. Villain: Terence Lewis (L.A.M.O.S.)."),
    (4, 9): ("0067",
        "Jerry is invited to work for a spy film. But what he doesn't know is the director is L. re in disguise and he plans to take revenge on all the other producers for refusing his film! In the b-story, while Jerry is absent, the spies must rule the WOOHP. Villain: Marco L."),
    (4, 10): ("Arnold the Great",
        "Following a humiliation in the lunchroom, Arnold is left depressed. That night, as they watch someone breaking into an armored van, Arnold dressed as a superhero appears, and attempts to capture the man. The van seals, and drives off a cliff. Sam, Clover, and Alex save Arnold beforehand, and make him swear to keep their identities secret. Geraldine Husk appears after the spies leave, and gives Arnold a utility belt. The next day, Arnold's superhero alter ego has been reported saving people, but the device is secretly brainwashing Arnold to destroy the spies. In a b story, Alex finds a stray puppy, and looks after him, as she attempts to find the owner. Villain: Geraldine Husk."),
    (4, 11): ("Mani-Maniac Much?",
        "Abducted all the ladies who visited one of the nail salons. Spies need to know - whose hands the case. Mandy and Clover are vying for that photo of their manicured nails placed on the cover of the magazine."),
    (4, 12): ("Déjà Cruise",
        "Dzherry sent spies to relax on a cruise ship, all of a sudden they have to experience the same events over and over again. Spy dream relax. After completing the mission once they realized - truly relax only at home."),
    (4, 13): ("Evil Bouquets are So Passe",
        "The girls must save the world's men from the clutches of Violet Vanderfleet, a jaded Dutch woman who wants all men dead."),
    (4, 14): ("Evil Heiress Much?",
        "In the world disappear rich. Spies sent to the house of the future potential victims. But it turns out this is not the innocent lamb. Sam came out against luxury and wealth. It turns out that this is not true."),
    (4, 15): ("Sis-KaBOOM-Bah",
        "After listening to a CD with the movements of the support teams, the girls become puppets running villain trying to escape from prison. Mandy and Clover are vying for the position of cheerleader group support. However, as the cheerleaders chose Arnold."),
    (4, 16): ("Evil Ice Cream Man Much?",
        "The seller of ice cream tries to drown the city, determined to avenge his reluctance to buy its products. Spy manages to stop him, but now a new attack - the city is moving a mountain of ice cream. Alex broke the mirror, and now believes that it offers some misfortune. And what do you think, what happens."),
    (4, 17): ("Beauty Is Skin Deep",
        "With strange makeup on the faces of spies forever fixed smile, melancholy or sadness. Clover is trying to flirt with one of the guys. However, nothing comes out."),
    (4, 18): ("Like, So Totally Not Spies: Part 1",
        "Alex, Clover and Sam bought a beautiful bracelet. But wearing them, the girl forgot everything related to espionage affair."),
    (4, 19): ("Like, So Totally Not Spies: Part 2",
        "Jerry tried to find out what happened with the spies. But he was kidnapped. Girls are sent to him. They understand that the only Jerry help them."),
    (4, 20): ("The Suavest Spy",
        "Spies need to catch a bandit, who can not catch. He was gallant, and is very beautiful, of course, the girls, when they met him forget about everything."),
    (4, 21): ("Spy Soccer",
        "Alex plays football in the women's team. But the insidious plans of the coach."),
    (4, 22): ("Spies on the Farm",
        "Spies are on the farm. Someone turns the inhabitants into dangerous types of vegetables."),
    (4, 23): ("Spies in Space",
        "One of the musicians was lost during the attack of aliens in space. Spies have to save him."),
    (4, 24): ("Totally Busted!: Part 1",
        "Dangerous virus got to Mendy. Now, Mendy, Keytlin and Dominic began to hunt for Alex, Clover and Sam. Mymy our spies against their work. Girls need to put an end to spying."),
    (4, 25): ("Totally Busted!: Part 2",
        "Mandy stole moms Alex, Clover and Sam. Girls are forced to go to the mountains, to save them, but fall in an avalanche."),
    (4, 26): ("Totally Busted!: Part 3",
        "Moms Alex, Clover and Sam could not come to terms with the news of the death of their daughters. Jerry decided to try to teach them to spy things, because we must also stop the Mandy with friends."),
    (5, 1): ("Evil Graduation",
        "Alex, Clover and Sam gathered for a graduation ceremony. Suddenly, at the festival all fall asleep."),
    (5, 2): ("Evil Roommate",
        "Sam settled with a very touchy girl. As it turns out, it is not quite simple. Jerry decided to give the girls a penthouse, so as not to split friends."),
    (5, 3): ("Evil Professor",
        "Fee for penthouse is expensive. Alex, Clover and Sam get a job in a cafe. Spy fall behind bars for helping Professor liar."),
    (5, 4): ("The Granny",
        "Jerry asks spies to help in the translation of the old prison criminals. However, as a result of loss of alertness girls, older gang of bandits again begins to rob."),
    (5, 5): ("Another Evil Boyfriend",
        "Clover began dating Blaine. However, during the meeting all the time there are different incidents. As it turned out, he wants to kill her."),
    (5, 6): ("Return of Geraldine",
        "Geraldine returned. She wants revenge spy. Now, as its hostages were Blaine and Clover."),
    (5, 7): ("Evil Sorority",
        "While a powerful mind-control chip goes missing, Clover decides she wants to join a sorority. The sorority starts trying to destroy all the other sororities."),
    (5, 8): ("Evil Gymnasts",
        "When the Romanian gymnastics team begin to behave like monkeys, the girls have to defeat their coach Nadia."),
    (5, 9): ("Evil Pizza Guys",
        "Spy manages to reconcile the two brothers, cooking pizza. As always, it was even worse - brothers became villains, which we must now stop."),
    (5, 10): ("Evil Shoe Designer",
        "Disappear famous critics. Alex, Clover and Sam are trying to find out someone is doing."),
    (5, 11): ("Virtual Stranger",
        "With the game helmet, Britney plays the role of \"supplier\" in the real world three computer villains, he immediately decided to take it over."),
    (5, 12): ("WOOHPersize Me!",
        "Villain, who previously worked in the agency, it is possible to create an army of students Malibu."),
    (5, 13): ("Evil Hotel",
        "Villain with star fever could abduct and lock in the underwater hotel of celebrities."),
    (5, 14): ("Totally Mystery Much?",
        "Scientists make a startling discovery in the Antarctic--a Yeti-like snow creature frozen in a block of ice! Meanwhile, Jerry informs Sam, Clover and Alex that there have been reports of a strange being terrorizing a posh ski resort. They Meet up with Martin & Diana."),
    (5, 15): ("Evil Sushi Chef (Jazz Hands' Return: Part 1)",
        "Someone attacked sushi restaurants. Jazz Henze is on the loose, and Sam start to lie to her friends about her employment in school."),
    (5, 16): ("Miss Spirit Fingers (Jazz Hands' Return: Part 2)",
        "With Sam's something going on. Clover and Alex began to follow her and find out that Sam is with Jazz Henz when it is trying to turn in all the memes, undercover."),
    (5, 17): ("Mime World (Jazz Hands' Return: Part 3)",
        "Jazz Henze was able to open the park with mimes. To carry out his plan helps him Sam. Alex and Clover have to learn what happens in reality and what their friend over to the forces of evil."),
    (5, 18): ("Evil Mascot",
        "Throughout the campus Malibu someone attacks the students. And what is more surprising, all the victims, it's athletes."),
    (5, 19): ("The Show Must Go On... Or Else",
        "Clover began taking lessons of theater, deciding to get as many fans as possible. Her boyfriend, whose name is William, with the words of Sam is just a pile of muscle insensitive."),
    (5, 20): ("Zero to Hero",
        "Jerry sent spies to fight with the creator of the serum that turns citizens into giants."),
    (5, 21): ("WOOHP-Tastic",
        "The long-standing friendship girls collapsing due to the vagaries of Clover, consider the implementation of the dirty work in jobs below their dignity, because she won the main competition WOOHP."),
    (5, 22): ("So Not Totally Groovy",
        "Spies sent to the boutique Gpouv carry out the next mission. They are opposed by villains - robots that once already defeated."),
    (5, 23): ("Ho-Ho-Ho No!",
        "Spies have not gone on holiday, despite the holidays. Alex, Clover and Sam must at all costs to defeat the villain, stop the unusual snowstorm, find out what kind of objects appeared over the city."),
    (5, 24): ("Totally Icky",
        "Spies need to find out who created the dirty tornadoes, floods of junk and huge dusty clubs have appeared in all the cities."),
    (5, 25): ("Totally Dunzo: Part 1",
        "When Jerry's mother, Mrs. Lewis, accidentally ingests a concentrated dose of pure evil, she becomes evil. Going under the pseudonym, \"Mr. X,\" she tricks Jerry into selling WOOHP, and replacing them with robots. The girls are stupefied at the sudden turn of events, and when a crime spree begins at the mall, the robots barely react. The girls call Jerry to see what's going on, but he gets kidnapped by the robots."),
    (5, 26): ("Totally Dunzo: Part 2",
        "With the help of a special device, the spy manages to destroy the evil of the world, however, it will not work with robots. Call for help, Mrs. Lewis, spy managed to save the world and now finally deserve a good rest."),
    (6, 1): ("The Anti-Social Network",
        "Mandy gets a social network called Mandy Book. with 1300 followers. But what does it have to do with frequent waves in the university."),
    (6, 2): ("Nine Lives",
        "Strange things began to happen in the world. All the famous sights of the world someone has turned into a place of entertainment for the cats. Spy to find out what happened, how to get everything back to normal, and why in this mission involved Felin Dion, professor of laboratory, which employs Alex."),
    (6, 3): ("Vide-o-No!",
        "They began to disappear game developers. Spies sent on a mission, and suddenly fall into a video game."),
    (6, 4): ("Super Mega Dance Party Yo!",
        "Dancers disappear. Mysterious Thief leaves traces only the left leg. Alex invited to a dance contest. Have spies there is another neighbor in the penthouse."),
    (6, 5): ("Pageant Problems",
        "Berta took from Jerry's access card to a secret laboratory where he conducted experiments with serum youth. Taking the serum, the woman again became young, and then signed up for the \"Miss Universe\" contest. It was found that the serum is unstable and Jerry instructed spies find Berta and bring her to prevent her death. But the woman does not want to lose his title because of what resists spy."),
    (6, 6): ("Grabbing the Bully by the Horns",
        "Clover persuades Alex and Sam learn together design. By Alex returns to her favorite - pig Uenki. On Hawaiian beaches strange creatures seen."),
    (6, 7): ("The Wedding Crasher",
        "Peril is afoot at Buckingham Palace when the famous American fashion designer Wera Vann creates a deadly robot wedding dress for the new Princess of England. The spies must defeat Wera or the wedding will be a disaster."),
    (6, 8): ("Celebrity Swipe",
        "Worldwide Celebrity disappear. They come back in a strange state. Somewhere to disappear their talents."),
    (6, 9): ("Super Sweet Cupcake Company",
        "Ever since the grand opening of a new cupcake company, people have been behaving strangely. Could there be a connection between the two?"),
    (6, 10): ("The Dusk of Dawn",
        "In Hollywood, there is something strange. From the film in the real world fall into two characters."),
    (6, 11): ("Dog Show Showdown",
        "Disappear famous dog. Spies sent to the dog show to find out what happens."),
    (6, 12): ("Mandy Doll Mania!",
        "In the world go Mandy doll. But they begin to happen strange things. They come to life and become angry."),
    (6, 13): ("Evil Ice Skater",
        "The girls have to find out what happened to several famous figure skaters, and are eventually involved in a mission to defeat Iceolina Hahiki, a teenage Hawaiian figure skater terrorist."),
    (6, 14): ("Inferior Designer!",
        "After investigating the disappearance of German interior designer Ingrid Yardstick, the girls are lead to a disgraced designer named Maggie, and her new objective is to force her designs on everyone in the world."),
    (6, 15): ("WOOHP-Ahoy!",
        "Jerry conducts a lecture on shipboard WOOHP. Alex, Clover and Sam too invited. Unexpectedly ship pirates attack."),
    (6, 16): ("Trent Goes Wild",
        "Trent finds spies after implementation of mission. Jerry forces to wipe memory to him. However he makes a mistake that results in terrible consequences."),
    (6, 17): ("Little Dude",
        "The former star of skateboard parks Krutysh destroys the earth, turning them into a huge platform for skateboarders to once again become popular. Because of its complex formula of cement, the world threatened to descend from its orbit and fly off into space. Spies must stop the old skateboarder to prevent a catastrophe."),
    (6, 18): ("Totally Switched Again!",
        "One of the inmates WOOHP invents device and changes bodies with Jerry. Meanwhile, Jerry's mother remembers how to be a spy."),
    (6, 19): ("Clowning Around!",
        "Claire Mlaine, an evil clown going by the moniker \"Bozette Slapstick,\" creates a makeup that turns people into clown-faced fools. The girls must go to her international lair \"a Tokyo sushi restaurant\" and fight her."),
    (6, 20): ("Astro Not",
        "When strange tides hit and things start floating, the girls are lead to a nutty wannabe astronaut named Aimee \"Cosmo Stratus\" Cooper, who intends on making the troubles continue."),
    (6, 21): ("Baddies on a Blimp",
        "Spy hired to accompany the prisoners to the island WOOHP. It happens in the security system fails and the prisoners trying to escape."),
    (6, 22): ("Jungle Boogie",
        "When plants take over Rio de Janeiro and other cities, the spies must defeat the technology-hating, forest-loving Brazilian woman Shelly Junglelove."),
    (6, 23): ("Danger T.V.",
        "By Clover comes her cousin Normie. Meanwhile, someone kidnaps celebrities. Spy sent on a mission, and Normie stays with Jerry."),
    (6, 24): ("Solo Spies",
        "When obsessive spy fan Lisa kidnaps spies for her human menagerie, the girls must stop her."),
    (6, 25): ("So Totally Versailles!: Part 1",
        "The Spies fashion design class wins a Trip to Versailles. This is the Part 1 of the one hour special."),
    (6, 26): ("So Totally Versailles!: Part 2",
        "Sam, Clover, and Alex realize that something very strange is going on after the attacks in the Palace of Versailles. Not only were they attacked by a very weird creature whose footprints are extremely odd, but they also soon discover that several students from their trip have also gone missing. After Jerry informs the girls that the missing key they discovered earlier is linked to Versailles itself, the spies flee from a palace statue that has come to life, as they are reunited with the rest of their class in a dungeon beneath the palace itself. Eventually they learn that Mr. Auguste used the stolen key to bring the statues at Versailles to life, so that he himself can become king. They must save themselves, their classmates, and the palace before it's too late."),
    (7, 1): ("Frankenpanda",
        "A giant panda unleashes frozen terror on the streets of Singapore."),
    (7, 2): ("It Takes a Slob",
        "A trashy villain messes with the Spies and Alex's chances with a new coach."),
    (7, 3): ("Totally Talented",
        "A vain online celebrity takes her plans for global domination offline."),
    (7, 4): ("Creepy Crawly Creature Catcher",
        "The hottest digital game just got real: giant creepy crawlies run riot."),
    (7, 5): ("Totally Vintage",
        "A famous chef sabotages digital appliances while Sam's cooking horrifies Clover."),
    (7, 6): ("It's Totally a Test",
        "A test turns real when the Spies encounter Vikings at the Singapore Museum."),
    (7, 7): ("Totally Trolling, Much?",
        "There's a new troll in town and Sam's video game gets trashed."),
    (7, 8): ("Mega Moon Cheese",
        "Paris is in chaos as the city turns to cheese."),
    (7, 9): ("What Woolly Mammoth",
        "Woolly mammoths rampage, and Alex tries to upcycle Clover's wardrobe."),
    (7, 10): ("The Dah-Who?",
        "Champion snowboarders go missing, and Alex's competitive edge is tested."),
    (7, 11): ("Totally Pawsome",
        "After a string of mysterious villain disappearances, Clover suspects a feline conspiracy-but before she can prove it, she's kidnapped by three angelic-looking cats with a sinister plan to infiltrate WOOHP from the inside."),
    (7, 12): ("Undercover Supervillains",
        "To thwart a Machiavellian scheme, the Spies go undercover as supervillains, commanding an army of henchmen. But as Alex revels in her new dark persona, her friends worry she might be slipping too far into character."),
    (7, 13): ("Over-Simulated",
        "The Spies and Toby's training day is sabotaged - but by whom?"),
    (7, 14): ("Mystery On the Woohp Express",
        "On a high-stakes ride aboard the WOOHP EXPRESS, the Spies join forces with Zerlina, Blaine, Britney, and Jerry to safeguard the new WOOHP-R. Clover's excitement at reuniting with her ex, Blaine, is cut short when Zerlina vanishes."),
    (7, 15): ("The Wild Life",
        "The spies go to a camp to catch the thief of a protected reserve."),
    (7, 16): ("Stink-O-Rama",
        "The spies' ecological perspectives, and especially Alex's, are called into question when they find themselves face to face with the creator of walking durians who attack polluting factories in the Amazon."),
    (7, 17): ("Pumpkin Particle Peril",
        "On the eve of Halloween, a space-time rift threatens to destroy LA by releasing pumpkin ghosts from another dimension onto its streets."),
    (7, 18): ("Something's Fishy",
        "Something is turning AIYA Academy upside down, and Zerlina goes undercover to investigate with the help of the Spies. The girls discover that having their boss as a teacher isn't as cool as they'd hoped."),
    (7, 19): ("Forever Liptastic",
        "When WOOHP stages a fake wedding to trap a villain who petrifies couples on their big day, Sam and Toby step into the roles of bride and groom."),
    (7, 20): ("Terrible Toddler Toys",
        "Singapore falls into chaos as a swarm of overexcited babies and their chasm-creating toys take over the city. The Spies soon discover that Cyberchac is behind the bizarre attack, intent on breaking into WOOHP by dismantling its shield."),
    (7, 21): ("Mandy's Mind-Blowing Mainframe",
        "When Sam and Glitterstar take an extra class at AIYA, they're shocked to see Mandy teaching, and even more surprised when they are sucked into her digital lesson. Now Clover and Alex must rescue them before they're trapped inside Mandy's world forever."),
    (7, 22): ("A Dog Gone Day",
        "A dog swap looks set to blow not only the royal mission but Sam's date."),
    (7, 23): ("GlitterSpy",
        "Glitterstar and Toby battle through the jungle to save the spies."),
    (7, 24): ("Oldies and Goodies",
        "Pop stars and performers start to go missing, and Toby has been nabbed along with them. The spies embark on an old-fashioned country cruise disguised as a girl group to save them -- which forces Sam to face her paralyzing stage fright."),
    (7, 25): ("Locked in Space",
        "When the spies are trapped and sent to WOOHP's space Prison, Toby helps them escape so they can prove their innocence. But in the process, he helps another inmate escape."),
    (7, 26): ("Cyber Sweetheart",
        "The ultimate villain rises up to take down the Spies once and for all."),
}

# Aeon Flux (Toon Diggity): IMDb + Aeon Flux Wiki order, locked Dec 8 2026. S1 = the 1991 Liquid Television
# shorts compiled as "Pilot"; S2 = the five 1992 shorts; S3 = the ten 1995 half-hours. The feed lists them
# all as S01 E01-; matched by name first ("Night" = Mirror), then by running number.
AEON_FLUX = [  # running order: (season, ep, name, synopsis)
    (1, 1, "Pilot", "Æon cuts a path through an army of Breen soldiers, many already dying from a plague carried by "
        "a strange blue beetle, to assassinate a sleeping Breen official, but a single stray tack may be her undoing."),
    (2, 1, "Gravity", "A kiss between passing transports leaves Æon with a hidden photo of a fellow passenger and his "
        "suitcase. To reach him, she has to make a mid-air leap onto the back of the plane."),
    (2, 2, "Mirror", "On an assassination mission, Æon slips into her target's home and gets sidetracked by a security "
        "camera, spilled coffee and a ruined hairdo, never noticing that another intruder got there first."),
    (2, 3, "Leisure", "After Trevor eats the eggs in her fridge, Æon heads out, aces a training course and infiltrates "
        "a strange base stocked with the same eggs, where she cracks one open under a microscope."),
    (2, 4, "Tide", "Æon rides a lift down a sea base level by level, hunting for the locker her key opens, while a "
        "handcuffed Trevor and her red-clad partner get distracted with each other along the way."),
    (2, 5, "War", "A full-scale battle between Monicans and Breen soldiers, told as a relay: the camera follows one "
        "fighter until they fall, then picks up whoever brought them down, with Æon just one hero among many."),
    (3, 1, "Utopia or Deuteranopia?", "After Bregna's chairman Clavius disappears, Trevor Goodchild takes power "
        "\"temporarily\" and puts the whole nation under camera surveillance. Æon teams up with Gildemere, a soldier "
        "still loyal to Clavius, to expose the coup, while Trevor has his own private plans for her."),
    (3, 2, "Isthmus Crypticus", "Trevor holds two humanoid bird creatures captive and tries to win over the female, "
        "while a rival scientist schemes to take her for himself. Æon and her old friend Una set out to reunite the "
        "pair, but Una has fallen for the male."),
    (3, 3, "Thanatophobia", "Under pressure to make the border more frightening, Trevor quietly lets Æon bomb the "
        "factory building it. Meanwhile, Breen lovers Onan and Sybil try to escape to Monica, and when a border turret "
        "wounds Sybil, both Trevor and Æon start meddling in the couple's lives."),
    (3, 4, "A Last Time for Everything", "Trevor has perfected human cloning, and Æon lets him copy her as part of a "
        "plan to cause him maximum pain. But as she trades places with her clone, Æon starts to lose herself and fall "
        "for Trevor all over again."),
    (3, 5, "The Demiurge", "The Monicans fight to launch the Demiurge, a godlike being that warps the minds of all who "
        "see it, into space, while Trevor believes it will bring lasting peace. Before it leaves, the Demiurge plants "
        "pieces of itself in a cat, a bird and a resurrected Monican agent."),
    (3, 6, "Reraizure", "Æon breaks into a Breen prison to recover compromising photos of herself and Trevor, killing a "
        "prisoner named Muriel on the way out. When Muriel's partner Rordy turns up, Æon helps him finish their "
        "mission against the memory-wiping Narghiles while hiding what she did."),
    (3, 7, "Chronophasia", "Sent to a Breen base researching an ancient virus, Æon finds it looks centuries old though "
        "it was built a month ago. A mysterious boy guides her through as she relives events again and again, and "
        "time stops making sense."),
    (3, 8, "Ether Drift Theory", "Æon and her friend Lindze infiltrate the Habitat, a refuge for mutants and artificial "
        "lifeforms surrounded by a sea of paralyzing fluid, to rescue Lindze's boyfriend and destroy the facility, just "
        "as Trevor arrives with an experiment of his own."),
    (3, 9, "The Purge", "Trevor captures Bambara, a brutal killer Æon has been chasing, and implants him with a "
        "Custodian, an artificial conscience he hopes to put in every citizen. Æon joins a group of women resisting "
        "the project, and ends up on a twisted game show built to prove she has a conscience."),
    (3, 10, "End Sinister", "Trevor's satellite, Aldis B, could speed up human evolution or wipe out half the planet. "
        "Æon steals its remote and, after meeting a strange alien, sleeps through the ages in its hibernation pod, "
        "waking in the distant future to see what the human race has become."),
]
_AEON_BY_NAME = {re.sub(r"[^a-z]", "", n.lower()): i for i, (_, _, n, _) in enumerate(AEON_FLUX)}
_AEON_BY_NAME["night"] = _AEON_BY_NAME["mirror"]

# Nightmare Ned (Toon Diggity): Wikipedia's 12 half-hours (our own texts for Robot Ned, Monster Ned, Ants,
# Magic Bus, Until Undeath; Wikipedia's, tidied, for the rest), each slot airs a whole half-hour (2-3 stories,
# confirmed on air Dec 8 2026). Names and texts joined with " / ". The feed's S01 E<n> plays half-hour n
# (Dec 8: the E03 slot aired #3 Monster Ned / Ants, E04 aired #4); its story names are ignored.
NN_OFFSET = 0
NIGHTMARE_NED = {
    1: ("Ned's Life as a Dog / A Doll's House",
        "When Ned is tricked into eating dog food thanks to a prank by Conrad and Vernon, he has a nightmare where he transforms into a dog. / Irked by his visiting cousins who force him to play with dolls, Ned accidentally breaks one of the dolls and tries to hide the damage. He goes to bed feeling guilty about it and dreams of turning into a doll himself."),
    2: ("Robot Ned / Dapper Dan",
        "Ned and his dad build a robot kit, but Dad refuses to read the instructions. That night, Ned dreams the robot is introduced as his new brother, and while it charms the rest of the family, Ned discovers its real plan and must destroy it before it destroys him. / After being scolded by his dad for being too forgetful while playing with his toys, Ned goes to sleep trying to \"remember not to forget,\" but ends up dreaming that he forgets to wear clothes to school."),
    3: ("Monster Ned / Ants",
        "When Ned tells his class that if he could be anyone, he'd be Gorpulon, a Godzilla-like monster, everyone laughs, and he's sent to the corner. In his dream he becomes the monster, terrorizing his classmates and battling a giant Abraham Lincoln, William Shakespeare and even Florence Henderson. / Ned's dad tries to get him excited about an old ant farm. Bored, Ned dozes off and dreams that he and his dad shrink down inside the colony, where Dad falls for the ant queen and Ned has to save them both from the ants' obsession with conformity."),
    4: ("Magic Bus / Until Undeath Do Us Part",
        "With Mom unable to drive him to school, Ned is stuck taking the bus. That night he dreams it's hijacked by a sinister ventriloquist dummy determined to drive it into the scorching sun, and Ned must defeat the puppet, save the other kids and impress the girl of his dreams. / Ned tries to watch a horror movie at the theater while being pestered by Joanie, a classmate with a crush on him. Hoping to get her off his back, he hands her a plastic toy ring from his candy box, only for Joanie to take it as a marriage proposal. Ned dozes off and dreams he's being chased by a zombie bride who's sure the ring means they're engaged."),
    5: ("Headless Lester / My, How You've Grown",
        "While at summer camp, Ned thinks the scary stories his counselors tell are pretty lame, especially the one about the so-called \"Headless Lester.\" Later that night, he dreams of the dreaded Lester chasing him in pursuit of a new human head. / Ned is frustrated with being young and wishes he could be older. Falling asleep, he dreams of becoming a teenager."),
    6: ("Tooth or Consequences / Show Me the Infidel",
        "Upset after losing his last baby tooth, Ned hides it so the Tooth Fairy can't find it. In his dream, the Tooth Fairy visits and convinces Ned to come back with her to Tooth Land. However, Ned learns that she actually plans on robbing him of all his teeth. / While at the amusement park with his family, Ned wants nothing more than to ride the house of horrors. While waiting in line, Ned falls asleep and dreams that he's next in line, but is forced to ride with an obnoxious patron named Dirk, who ruins the experience for him."),
    7: ("Willie Trout / House of Games",
        "Dad tries to spend some quality time with Ned by taking him on a fishing trip, hoping to catch the legendary \"Willie Trout.\" Bored, Ned falls asleep and dreams Willie Trout has bitten Dad's head off and he must find it within the belly of the enormous fish. / Fearful that the house is haunted, Ned is assured by his dad that the spooky noises he hears are just the house \"expanding and contracting\" and that there's nothing to be afraid of. When Ned falls asleep, he dreams of the house and everything in it coming to life."),
    8: ("Girl Trouble / Canadian Bacon",
        "Ned is embarrassed after being tricked into using the girls' restroom by Conrad and Vernon. He ends up falling asleep in the schoolyard and dreams about becoming a girl. In his dream, the two school bullies end up falling for him. / Ned brings home a piglet, but learns that one of his favorite foods, Canadian bacon, is made of pig. That night, Ned dreams that his pet pig can talk and goes to live with its family in Canada. Ned soon finds out that the pig family is trying to fatten him up in order to eat him for Christmas dinner."),
    9: ("Abduction / Bad Report Card",
        "After watching news reports of mysterious happenings involving cattle being defaced with mustache drawings, Ned goes to bed in his cow pajamas and dreams of being abducted by aliens, who mistake him for a cow. Now Ned must find a way off the ship and save all of the Earth cows that have been abducted. / Thinking he's received bad grades, Ned tears up his report card and goes to bed feeling guilty about it. He dreams that he's sent to jail for \"one whole weekend\" to reflect upon his actions."),
    10: ("Testing... Testing... / The Accordion Lesson",
        "Ned stays up late studying and falls asleep dreaming of receiving a blank exam paper. Attempting to find the questions, Ned ends up in the surreal world of Muck the Answer Bird, who puts him in strange circumstances. / To appease his mom, Ned takes accordion lessons from a strange woman named Madame Olga. Ned falls asleep and dreams that his overly enthusiastic teacher forces him to perform as her organ-grinder monkey."),
    11: ("Along for the Ride / Steamed Vegetables",
        "Ned is stuck on a family road trip, and his parents and baby sister are quickly wearing on his nerves. He falls asleep and dreams that he and his family check into a run-down motel, run by an innkeeper who gives him the creeps. / Ned is forced to rehearse for his school play about nutrition and is terribly anxious. He falls asleep practicing his lines and is surprised to find himself on stage with an audience of rather angry \"steamed\" vegetables."),
    12: ("Lucky Abe / The Dentist / The Ballad of Conrad and Vernon",
        "Ned accidentally swallows a penny while attempting a magic trick as seen by his idol Frank Grimes. He faints and dreams that the magician himself performs a magical surgery on him to remove the penny, in front of a live audience. / Ned goes to the dentist for a checkup and assures his mom that he's perfectly able to see the dentist on his own. He falls asleep and dreams of his twisted dentist sending him on a terrifying journey through his own mouth of rotting teeth. / A clip show episode in which Ned recites a poem he's written about the two bullies Conrad and Vernon, and all the trouble they've caused Ned throughout the series."),
}

# Story order as TVmaze/TMDB number them (the feed's E<n> labels): name -> n
_NN_STORIES = ["Ned's Life as a Dog", "A Doll's House", "Robot Ned", "Dapper Dan", "Monster Ned", "Ants", "Magic Bus",
               "Until Undeath Do Us Part", "Headless Lester", "My, How You've Grown", "Tooth or Consequences",
               "Show Me the Infidel", "Willie Trout", "House of Games", "Girl Trouble", "Canadian Bacon", "Abduction",
               "Bad Report Card", "Testing... Testing...", "The Accordion Lesson", "Along for the Ride",
               "Steamed Vegetables", "Lucky Abe", "The Dentist", "The Ballad of Conrad and Vernon"]

def _nn_story(name):
    k = re.sub(r"[^a-z]", "", name.lower()).replace("til", "until") if name.lower().startswith("'til") else \
        re.sub(r"[^a-z]", "", name.lower())
    for i, n in enumerate(_NN_STORIES, 1):
        if re.sub(r"[^a-z]", "", n.lower()) == k and i in NIGHTMARE_NED:
            return i
    return None

# Super Milk Chan, Toon Diggity / Eel (Dec 9 2026). Feed: "Super Milk Chan USA NN". Slot length decides
# the series: ~25 min = OH! Super Milk Chan (2000, 12 half-hours; confirmed on air Dec 9: "USA 03" =
# the wine-ship episode, Americanized title on screen), ~8 min = the 1998 shorts (14, original titles).
MILK_CHAN_1998 = [  # index = episode - 1: (name, desc) — Bandai Channel's official teasers, translated
    ("Enter Milk Chan", "The mysterious girl Milk Chan appears! We'll be taking it nice and easy."),
    ("Something Like a Tokarev", "Milk Chan's first mission! This is how she'll be solving cases?"),
    ("It's Ecology, Milk Chan", "Milk Chan's first capture! We'll just wing it."),
    ("Totally Unexpected Animal Event", "Milk Chan goes on a rampage! She does whatever she pleases."),
    ("Milk's Challenger of Fire", "Milk Chan is totally confused!? She's completely forgotten all about it."),
    ("Milk's Appraise Anything Team", "Milk Chan loses it! Somehow it all counts as solved."),
    ("Super Milk Chan's Boy Knife", "Milk Chan is furious! She turns it right back on everyone."),
    ("Stolen Fighting Spirit", "Milk Chan's first title defense!? Mission accomplished."),
    ("Tomyamkun Illusion", "Milk Chan's big blunder! She plays dumb."),
    ("Mice Die 2 Times", "Milk Chan is very satisfied! Orders? Forget them."),
    ("The President That Dashes Through Time", "Milk Chan time-travels! The President has a terrible time of it too."),
    ("Tetsuko's Blast of a First Date", "Milk Chan, sushi time! Anyway, Tetsuko's not here today, so we just can't do this anymore."),
    ("Hunting Old Men in the Name of Heaven", "Milk Chan's big disguise! She turns into an old man."),
    ("Farewell Milk Chan", "Milk Chan is a huge nuisance! She keeps the President company."),
]
OH_MILK_CHAN = [  # index = episode - 1: (name, desc) — Americanized (Adult Swim) titles as shown on air; descs Wikipedia, tidied
    ("The Trouble With Money",
     "A counterfeiter is making money that closely resembles the real thing. Milk is sent to uncover him, and soon discovers his one weakness: Belgian waffles!"),
    ("How I Learned to Stop Worrying and Drop the Bomb",
     "After dreaming that klansmen try to kill him with a guillotine, the President fires a missile at his own country. He tries to get Milk to do something, but ends up getting sidetracked to the point where the missile ends up hitting a random target — the President himself."),
    ("The Mysterious Case of the Red Wine Tide Vintage 1961",
     "A ship carrying a load of wine sinks in the middle of the ocean. Milk is sent to aid the drunken fish."),
    ("Gross Encounters of the Worst Kind",
     "Aliens, seeking new sources of food, have kidnapped the President. Milk goes out to find him but doesn't know where to start."),
    ("The Games People Play",
     "Milk seeks a way to make a better version of her favorite treat, mochi (rice cakes). Her searches are interrupted when the President orders her to find a missing baby."),
    ("Homeless Is Where the Heart Is",
     "After the cardboard houses of the homeless burn down, the President orders Milk to build them new homes."),
    ("When Pigs Fly",
     "A mishap involving sexual harassment causes trouble at a pig leg factory. Two pigs in love escape and are now defecting. Milk is ordered to stop them, but she's too busy eating her own snacks."),
    ("Sounds Like Your Problem to Me",
     "Milk accidentally eats a priceless Tyrannosaurus rex egg, but the President is too busy crying over his lost cat to worry. In order to smooth things over, Milk sets out to find his cat."),
    ("When Traveling Through Life, Watch Your Baggage",
     "There's a rash of purse thefts in nursing homes. Milk is sent out, with the aid of an old man robot, to combat it."),
    ("If It Ain't Broke, Just Wait Awhile 'Cuz It Will Be",
     "Tetsuko breaks down due to her 2,000th fart. Before Milk has a chance to fix her, she's sent to combat a killer bear."),
    ("If at First You Don't Succeed, Do Another Take",
     "An outtakes episode, hosted by Dr. Eyepatch and a man with three eyes who claims to be the show's creator."),
    ("The Day After the Day After Tomorrow... Last Episode",
     "Reality is being warped by a machine that resembles a shiitake mushroom. Milk is sent to take care of the problem, but has some trouble as the mushroom's rays keep sending her back in time."),
]
_MILK_CHAN_RE = re.compile(r"^(?:the )?(?:oh!? )?super milk[- ]chan(?: show| usa)?$", re.I)

GUNSMITH_CATS = [  # index = episode - 1: (name, synopsis)
    ("The Neutral Zone",
     "Gun experts Rally Vincent and Minnie May Hopkins, who run a Chicago gun shop, are pushed by "
     "ATF agent Bill Collins into breaking a gun-smuggling ring tied to underboss Jonathan Washington."),
    ("Swing High!",
     "Bill and the Gunsmith Cats have to work underground when a Russian hit woman starts wiping out evidence."),
    ("High Speed Edge",
     "The Gunsmith Cats are ready to get an award from Senator Haints but Bloody Pierce is ready for them."),
]

# Per-episode sub-titles the feed doesn't carry: (show, season, episode) -> sub-title
EPISODE_SUBS = {
    ("Homeless in Denton", 2, 5): "Fry St. Fair '06",
    ("In Living Color", 4, 24): "What If Barbra Streisand Was Black?",   # feed: "What if Barbara Streisand was Black?"
}

# Eel shows the feed sends with no episode number: fetch a SHOW-level synopsis
# (TMDB -> TVmaze -> TVDB, then OMDb). Value = the name to try on OMDb/IMDb if it differs.
# The feed sends films as "<Franchise> Movie" + sub-title "<Film> (YYYY)" + a fake S/E.
# Shown film-style instead: "<Franchise>: <Film> (YYYY)", no S/E, TMDB movie lookup.
# FILM_CANON fixes known films to TMDB's exact title (keyword in the sub-title -> canonical).
_FILM_FRANCHISE = re.compile(r"^(.*\S)\s+(?:Movie|OVA)$", re.I)   # "DBZ Movie"/"DBZ OVA" + "<Film> (YYYY)"
FILM_CANON = {
    "tree of might": "Dragon Ball Z: The Tree of Might (1990)",
    "bardock":       "Dragon Ball Z: Bardock - The Father of Goku (1990)",
}

# Episode names the feed spells differently from TVmaze/TVDB: (show, feed name) -> lookup name
EP_NAME_ALIAS = {
    ("Beavis and Butt-Head", "PTA"): "P.T.A.",
    ("Beavis and Butt-Head", "The Final Judgment of Beavis"): "The Final Judgement of Beavis",
}

EEL_SHOW_LOOKUP = {
    "The Super Milk-Chan Show": "The Super Milk Chan Show",      # IMDb spelling
    "Mighty Mouse: The New Adventures (1987)": None,
    # episodic shows whose episode text is missing or non-English in the DBs -> show synopsis
    "Space Goofs": None,
    "Funky Cops": None,
    "Free for All (2003)": None,
    # no episode text in any DB (Nov 27 2026 check) -> show-level synopsis (TMDB/TVmaze/TVDB, then IMDb)
    "1000 Ways to Die": None,
    "Storm Hawks": None,
    "Beyblade": None,
}

# Multi-part specials the feed sends as "<Title>: Part N" / "<Title> (N)" with no S/E:
# treat Part N as S01 E N so the episode name + synopsis come from the DBs.
PART_AS_EPISODE = {"This Is America, Charlie Brown"}
_PART_TAIL = re.compile(r"^(.*?)\s*(?::\s*Part\s+(\d{1,2})|\(\s*(?:Part\s+)?(\d{1,2})\s*\)|\s+Part\s+(\d{1,2}))\s*$", re.I)

# Non-English overview guard: TMDB falls back to the original language (Space Goofs and
# Funky Cops come back in French). Such text is skipped so the next source is tried.
_FOREIGN_WORDS = {"le", "la", "les", "des", "du", "de", "une", "un", "est", "et", "dans", "pour",
                  "qui", "sur", "pas", "avec", "sont", "au", "aux", "il", "elle", "ils", "leur",
                  "en", "à", "ne", "se", "ce", "mais", "d", "l", "être", "très", "lui"}
def _looks_foreign(text):
    words = re.findall(r"[a-zà-ÿ]+", (text or "").lower())
    if len(words) < 6:
        return False
    return sum(1 for w in words if w in _FOREIGN_WORDS) / len(words) > 0.15
_PLACEHOLDER_EP = re.compile(r"^[ÉE]pisod[ei]o?\s*#?\d+(?:\.\d+)?$", re.I)   # also OMDb's "Episode #1.5"   # "Episode 23"/"Épisode 4" = no real name

# ── Part-marker standardization (guardrail across all 3 Eel channels) ──────
# Normalize two-parter markers to "Title: Part N": "(1)/(2)", "(Part One)",
# "City of Stone: Part Four", bare " Part Two" -> ": Part 1/2/4...". Conservative:
# acts only on an explicit "Part" keyword or a trailing 1-2 digit "(N)"; never touches
# "Mock 5", "D2", or 4-digit years like "(1995)". Applied to title AND sub-title.
_WORDNUM = {"one":1,"two":2,"three":3,"four":4,"five":5,"six":6,"seven":7,"eight":8,"nine":9,"ten":10}
def _wordnum(w):
    w = w.strip().lower()
    return _WORDNUM.get(w, int(w) if w.isdigit() else None)
def norm_parts(title):
    if not title:
        return title
    t = title.rstrip()
    def mk(base, n):
        return base.rstrip().rstrip(":,").rstrip() + f": Part {n}"
    m = re.search(r'\s*\(\s*Part\s+([A-Za-z]+|\d{1,2})\s*\)\s*$', t, re.I)   # "(Part One)"/"(Part 1)"
    if m and _wordnum(m.group(1)): return mk(t[:m.start()], _wordnum(m.group(1)))
    m = re.search(r'\s*\(\s*(\d{1,2})\s*\)\s*$', t)                          # "(1)"/"(2)"
    if m: return mk(t[:m.start()], int(m.group(1)))
    m = re.search(r'\s*:?\s*Part\s+([A-Za-z]+|\d{1,2})\s*$', t, re.I)        # ": Part X"/" Part X"
    if m and _wordnum(m.group(1)): return mk(t[:m.start()], _wordnum(m.group(1)))
    return t

# Normalize a title/segment name to a match key (mirrors build_guide.py _norm) so the
# feed's TMDB-sourced names resolve to the authoritative guide regardless of case,
# punctuation, accents, "&"/"and", or part-marker spelling ("(1)" == ": Part One").
def _guide_norm(s):
    s = unicodedata.normalize("NFKD", s or "")
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = s.lower().replace("&", "and")
    s = re.sub(r'\bpart\s+(one|two|three|four|five|six|seven|eight|nine|ten)\b',
               lambda m: "part" + str(_WORDNUM[m.group(1)]), s)
    s = re.sub(r'[:\-]?\s*part\s*(\d{1,2})\b', lambda m: " part" + m.group(1), s)
    s = re.sub(r'\(\s*(\d{1,2})\s*\)\s*$', lambda m: " part" + m.group(1), s.strip())
    return re.sub(r'[^a-z0-9]', '', s)

# ── Per-show air-order override guide ──────────────────────────────────────
# Some Eel/Fizz shows are numbered by the feed in its own (broadcast) order, which
# the metadata DBs don't share (TMDB/IMDb use production/DVD order), so a DB lookup
# by the feed number lands on the wrong episode. fizz_guide.json maps the feed
# straight to the real episode, built OFFLINE from authoritative guides:
#   { "<Show>": {"mode": "absolute"|"se"|"name", "eps": <list|dict>} }
#   - mode "absolute": eps is a list indexed by the feed's absolute episode number
#     (feed_ep-1). Batman: The Animated Series — Wikipedia broadcast order + Wiki
#     S/E, synopsis from IMDb (matched by title), titles normalized "X: Part N".
#   - mode "se": eps is a dict keyed "<season>.<episode>". Garfield and Friends —
#     feed S/E already matches IMDb; segments joined " / ", per-segment IMDb
#     synopsis " / "-joined where IMDb labels them, else the full episode synopsis.
#   - mode "name": eps is a dict keyed by _guide_norm(<episode or segment name>). Used
#     when the feed numbers the show on TMDB's grid but TMDB/IMDb disagree on the
#     NUMBERING (so a by-number key would misalign). We resolve the item's name (the
#     feed's sub-title, else the TMDB episode name for the feed's S/E) and match THAT.
#     The displayed S/E is left as the feed's. Gargoyles (non-segmented: name -> that
#     episode's IMDb title+synopsis, Part-normalized). Dexter's Laboratory / Rocko's
#     Modern Life (SEGMENTED: the feed labels each half-hour slot with one TMDB segment;
#     every segment name maps to its IMDb HALF-HOUR -> all segment titles joined " / "
#     plus the half-hour's IMDb synopsis, Garfield-style). Non-matches fall through to
#     the normal TMDB/TVmaze/TVDB path, so the guide can only improve, never corrupt.
FIZZ_GUIDE_FILE = "fizz_guide.json"
def load_fizz_guide():
    try:
        with open(FIZZ_GUIDE_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception as e:
        print(f"  fizz guide: {FIZZ_GUIDE_FILE} not loaded ({e})")
        return {}
FIZZ_GUIDE = load_fizz_guide()

# ── title parser ──
YEAR_ANY = re.compile(r'\((?:19|20)\d\d\)')
YEAR_END = re.compile(r'\s*(\((?:19|20)\d\d\))\s*$')
STRONG = re.compile(
    r'(?<![A-Za-z0-9])'
    r'(?:S(\d{1,2})\s*E[Pp]?\s*(\d{1,2})(?:\s*-\s*E?(\d{1,2}))?'
    r'|(\d{1,2})x(\d{1,2})(?:-(\d{1,2}))?)'
    r'(?![A-Za-z0-9])', re.I)
EP_MARK  = re.compile(r'(?<![A-Za-z0-9])E[Pp][Ss]?\s*(\d{2,4})(?![A-Za-z0-9])')
P_NdashN = re.compile(r'(?:^|\s)(\d{1,2})-(\d{2})$')
P_EPISODE= re.compile(r'(?:^|\s)Episode\s+(\d+)$', re.I)
P_DIGITS = re.compile(r'(?:^|\s)T?(\d{2,4})$')
P_TFRONT = re.compile(r'^T(\d{2,4})\s+(\S.*)$')
P_TFRONT_PART = re.compile(r'^T\d{2,4}[a-z]\s+(\S.*)$', re.I)   # "T107b Tenchi Muyo! Mihoshi Special": in-between special, no real S/E

def _digits_to_se(d, show):
    if show.strip().lower() in ABSOLUTE_SHOWS: return 1, int(d)
    if len(d) == 2: return 1, int(d)
    if len(d) == 3: return (1, int(d[1:])) if d[0] == '0' else (int(d[0]), int(d[1:]))
    if len(d) == 4: return int(d[:2]), int(d[2:])
    return 1, int(d)

def _clean(s):
    s = re.sub(r'^[\s_\-–—]+|[\s_\-–—]+$', '', s.strip())   # incl. en/em dashes
    return re.sub(r'\s{2,}', ' ', s).strip()

def _rename(title):
    m = YEAR_END.search(title)
    yr = " " + m.group(1) if m else ""
    base = title[:m.start()].strip() if m else title
    if base in RENAMES:
        base = RENAMES[base]
        if YEAR_END.search(base):
            yr = ""              # canonical already carries its year: no "(1987) (1987)"
    else:
        for rx, canon in REGEX_RENAMES:
            if rx.match(base):
                base = canon
                yr = ""          # canonical already carries any year it needs
                break
    if base in DROP_YEAR:
        yr = ""                  # strip the source year for these titles
    return (base + yr).strip()

def parse_title(raw):
    """Return (title, subtitle_or_None, season_or_None, ep_or_None, ep_end_or_None)."""
    t = html.unescape(raw).strip().replace('_', ' - ')
    t = re.sub(r'\s{2,}', ' ', t)
    title, subtitle, season, ep, ep_end = t, None, None, None, None

    m = STRONG.search(t)
    if m:
        if m.group(1):
            season, ep = int(m.group(1)), int(m.group(2))
            ep_end = int(m.group(3)) if m.group(3) else None
        else:
            season, ep = int(m.group(4)), int(m.group(5))
            ep_end = int(m.group(6)) if m.group(6) else None
        title = _clean(t[:m.start()])
        subtitle = _clean(YEAR_ANY.sub('', t[m.end():])) or None
        return _rename(title), subtitle, season, ep, ep_end

    m = EP_MARK.search(t)
    if m:
        show = _clean(t[:m.start()])
        season, ep = _digits_to_se(m.group(1), show)
        subtitle = _clean(YEAR_ANY.sub('', t[m.end():])) or None
        return _rename(show), subtitle, season, ep, None

    segs = re.split(r'\s+-\s+', t)
    def peel(front):
        for rx, kind in ((P_NdashN,'nd'),(P_EPISODE,'ep'),(P_DIGITS,'dig')):
            mm = rx.search(front)
            if not mm: continue
            pref = front[:mm.start()].strip()
            if kind == 'nd': return pref, int(mm.group(1)), int(mm.group(2))
            if kind == 'ep': return pref, 1, int(mm.group(1))
            se, e = _digits_to_se(mm.group(1), pref); return pref, se, e
        return None
    if len(segs) >= 2:
        c = peel(segs[-1].strip())
        if c and c[0] == '':
            _, season, ep = c; title = _clean(" - ".join(segs[:-1]))
        else:
            subtitle = segs[-1].strip()
            c = peel(" - ".join(segs[:-1]))
            if c: title, season, ep = _clean(c[0]), c[1], c[2]
            else:
                # the episode name itself may contain " - " ("SOUTH PARK 316 - Are you there
                # God - It's me, Jesus"): find the earliest "<Show> <3-4 digits>" prefix.
                for i in range(1, len(segs) - 1):
                    mm = re.search(r'^(.*\S)\s+(\d{3,4})$', " - ".join(segs[:i]).strip())
                    if mm:
                        season, ep = _digits_to_se(mm.group(2), mm.group(1))
                        title = _clean(mm.group(1)); subtitle = " - ".join(segs[i:]).strip()
                        break
                else:
                    title = _clean(" - ".join(segs[:-1]))
    else:
        c = peel(t)
        if c: title, season, ep = _clean(c[0]), c[1], c[2]
        else:
            fp = P_TFRONT_PART.match(t)
            fm = P_TFRONT.match(t)
            if fp:
                title = _clean(fp.group(1))                     # drop the code, keep the title, no S/E
            elif fm:
                season, ep = _digits_to_se(fm.group(1), fm.group(2))
                title = _clean(fm.group(2))
    return _rename(title), subtitle, season, ep, ep_end


# ───────────────────────── TMDB episode descriptions ──────────────────────
# Optional: set the TMDB_API_KEY env (GitHub Secret). If absent, descriptions
# are simply skipped and the EPG is generated exactly as before.
TMDB_KEY        = os.environ.get("TMDB_API_KEY", "").strip()
TMDB_BASE       = "https://api.themoviedb.org/3"
TMDB_LANG       = "en-US"
DESC_CACHE_FILE = "desc_cache.json"

# Force a TMDB show id when search picks the wrong one: {"Show Name": 1234}
SHOW_TMDB_OVERRIDES = {"DuckTales (1987)": 720,   # TMDB id 720 = the 1987 series, not the 2017 reboot
                       "Teen Titans": 604,         # the 2003 series; TMDB's top hit is Teen Titans Go!
                       "Digimon: Digital Monsters": 31654}   # Adventure (S1) + Adventure 02 (S2)

_QYEAR = re.compile(r'\s*\(((?:19|20)\d\d)\)\s*$')
_tmdb_session = requests.Session()

def load_desc_cache():
    try:
        with open(DESC_CACHE_FILE, encoding="utf-8") as f:
            c = json.load(f)
            for k in ("shows","episodes","tvmaze_shows","tvmaze_episodes","tmdb_seasons",
                      "tvmaze_eplist","tvdb_shows","tvdb_episodes",
                      "tvmaze_namemap","tvdb_namemap","tmdb_movies","show_syn"):
                c.setdefault(k, {})
            if not c.get("_tvdb_v2"):                    # refresh TVDB layer once (/eng + slug overrides)
                c["tvdb_shows"] = {}; c["tvdb_episodes"] = {}; c["_tvdb_v2"] = True
            if not c.get("_meta_v3"):                    # refresh episode caches once to capture episode NAMES
                for _k in ("episodes","tvmaze_episodes","tvdb_episodes","tvmaze_eplist"): c[_k] = {}
                c["_meta_v3"] = True
            if not c.get("_tvdb_v3"):                    # drop TVDB "first episode" fallbacks (DBZ/Tenchi bug)
                c["tvdb_episodes"] = {}; c["_tvdb_v3"] = True
            return c
    except Exception:
        return {"shows": {}, "episodes": {}, "tvmaze_shows": {}, "tvmaze_episodes": {},
                "tmdb_seasons": {}, "tvmaze_eplist": {}, "tvdb_shows": {}, "tvdb_episodes": {},
                "tvmaze_namemap": {}, "tvdb_namemap": {}, "tmdb_movies": {}, "show_syn": {}}

def save_desc_cache(cache):
    with open(DESC_CACHE_FILE, "w", encoding="utf-8") as f:
        json.dump(cache, f, ensure_ascii=False, indent=0, sort_keys=True)

def _tmdb_get(path, **params):
    params["api_key"] = TMDB_KEY
    for _ in range(3):
        try:
            r = _tmdb_session.get(TMDB_BASE + path, params=params, timeout=20)
            if r.status_code == 429:
                time.sleep(int(r.headers.get("Retry-After", "2")) + 1); continue
            return r.json() if r.status_code == 200 else None
        except requests.RequestException:
            time.sleep(1)
    return None

def _resolve_show_id(show, cache):
    if show in SHOW_TMDB_OVERRIDES:
        return SHOW_TMDB_OVERRIDES[show]
    key = show.lower()
    if key in cache["shows"]:
        return cache["shows"][key]                       # may be None = "searched, not found"
    ym = _QYEAR.search(show)
    query = show[:ym.start()].strip() if ym else show
    params = {"query": query}
    if ym: params["first_air_date_year"] = ym.group(1)
    if show in TMDB_QUERY:
        params = {"query": TMDB_QUERY[show][0], "first_air_date_year": TMDB_QUERY[show][1]}
    data = _tmdb_get("/search/tv", **params)
    sid = data["results"][0]["id"] if (data and data.get("results")) else None
    cache["shows"][key] = sid
    return sid

def _rec(v):
    """Normalize a cached episode value -> (overview, name). Legacy str = overview only."""
    if isinstance(v, dict):
        return (v.get("o") or ""), (v.get("n") or "")
    return (v or ""), ""

def _tmdb_meta(show, season, ep, cache):
    if not TMDB_KEY:
        return "", ""
    sid = _resolve_show_id(show, cache)
    if not sid:
        return "", ""
    ck = f"{sid}|{season}|{ep}"
    if ck in cache["episodes"]:
        return _rec(cache["episodes"][ck])
    data = _tmdb_get(f"/tv/{sid}/season/{season}/episode/{ep}", language=TMDB_LANG)
    ov = ((data or {}).get("overview") or "").strip()
    nm = ((data or {}).get("name") or "").strip()
    cache["episodes"][ck] = {"o": ov, "n": nm}
    return ov, nm

# ── TVmaze fallback (keyless) ──
ENABLE_TVMAZE = True
TVMAZE_BASE   = "https://api.tvmaze.com"
_TAGS = re.compile(r"<[^>]+>")

def _tvmaze_get(path, **params):
    for _ in range(3):
        try:
            r = _tmdb_session.get(TVMAZE_BASE + path, params=params, timeout=20)
            time.sleep(0.2)                               # ~5 req/s: well under TVmaze's limit
            if r.status_code == 429:
                time.sleep(int(r.headers.get("Retry-After", "5")) + 1); continue
            if r.status_code == 200:
                return r.json()
            return None                                  # 404 = no such episode
        except requests.RequestException:
            time.sleep(1)
    return None

def _resolve_tvmaze_id(show, cache):
    key = show.lower()
    if key in cache["tvmaze_shows"]:
        return cache["tvmaze_shows"][key]
    ym = _QYEAR.search(show)
    query = show[:ym.start()].strip() if ym else show
    data = _tvmaze_get("/singlesearch/shows", q=query)
    tid = data.get("id") if isinstance(data, dict) else None
    cache["tvmaze_shows"][key] = tid
    return tid

def _tvmaze_meta(show, season, ep, cache):
    tid = _resolve_tvmaze_id(show, cache)
    if not tid:
        return "", ""
    ck = f"{tid}|{season}|{ep}"
    if ck in cache["tvmaze_episodes"]:
        return _rec(cache["tvmaze_episodes"][ck])
    data = _tvmaze_get(f"/shows/{tid}/episodebynumber", season=season, number=ep)
    d = data if isinstance(data, dict) else {}
    ov = html.unescape(_TAGS.sub("", d.get("summary") or "")).strip()
    nm = (d.get("name") or "").strip()
    cache["tvmaze_episodes"][ck] = {"o": ov, "n": nm}
    return ov, nm

def _tvmaze_eplist(tid, cache):
    """Flat list of regular-episode summaries in air order (index 0 = ep 1). Cached."""
    key = str(tid)
    if key in cache["tvmaze_eplist"]:
        return cache["tvmaze_eplist"][key]
    data = _tvmaze_get(f"/shows/{tid}/episodes")
    lst = []
    if isinstance(data, list):
        for e in data:
            if e.get("season") and e.get("number"):          # skip specials
                lst.append({"o": html.unescape(_TAGS.sub("", e.get("summary") or "")).strip(),
                            "n": (e.get("name") or "").strip()})
    cache["tvmaze_eplist"][key] = lst
    return lst

def _tmdb_seasons(sid, cache):
    """[[season_number, episode_count], ...] for regular seasons. Cached."""
    key = str(sid)
    if key in cache["tmdb_seasons"]:
        return cache["tmdb_seasons"][key]
    data = _tmdb_get(f"/tv/{sid}")
    seasons = []
    if data:
        for s in data.get("seasons", []):
            if s.get("season_number", 0) >= 1 and s.get("episode_count"):
                seasons.append([s["season_number"], s["episode_count"]])
    seasons.sort()
    cache["tmdb_seasons"][key] = seasons
    return seasons

def _split_by_tmdb_seasons(show, absN, cache):
    """Absolute episode -> (season, episode) using TMDB's season sizes; (1, absN) if unknown."""
    sid = _resolve_show_id(show, cache) if TMDB_KEY else None
    rem = absN
    for snum, cnt in (_tmdb_seasons(sid, cache) if sid else []):
        if rem <= cnt:
            return snum, rem
        rem -= cnt
    return 1, absN

def _absolute_meta(show, absN, cache):
    """Treat absN as an ABSOLUTE episode number and resolve via the show's episode list."""
    if not absN or absN < 1:
        return "", ""
    tid = cache["tvmaze_shows"].get(show.lower())               # set during the TVmaze direct try
    if tid:
        lst = _tvmaze_eplist(tid, cache)
        if 1 <= absN <= len(lst):
            o, n = _rec(lst[absN - 1])
            if o or n:
                return o, n
    sid = _resolve_show_id(show, cache) if TMDB_KEY else None
    if sid:
        rem = absN
        for snum, cnt in _tmdb_seasons(sid, cache):
            if rem <= cnt:
                ck = f"{sid}|{snum}|{rem}"
                if ck not in cache["episodes"]:
                    data = _tmdb_get(f"/tv/{sid}/season/{snum}/episode/{rem}", language=TMDB_LANG)
                    cache["episodes"][ck] = {"o": ((data or {}).get("overview") or "").strip(),
                                             "n": ((data or {}).get("name") or "").strip()}
                return _rec(cache["episodes"][ck])
            rem -= cnt
    return "", ""

# ── TheTVDB fallback (third source; strong on old-cartoon episode overviews) ──
TVDB_KEY   = os.environ.get("TVDB_API_KEY", "").strip()
TVDB_BASE  = "https://api4.thetvdb.com/v4"
ENABLE_TVDB = bool(TVDB_KEY)
_TVDB_TOKEN = None

def _tvdb_login():
    global _TVDB_TOKEN
    if not TVDB_KEY:
        return None
    try:
        r = _tmdb_session.post(TVDB_BASE + "/login", json={"apikey": TVDB_KEY}, timeout=20)
        _TVDB_TOKEN = r.json().get("data", {}).get("token") if r.status_code == 200 else None
    except requests.RequestException:
        _TVDB_TOKEN = None
    return _TVDB_TOKEN

def _tvdb_get(path, **params):
    global _TVDB_TOKEN
    if not TVDB_KEY:
        return None
    if _TVDB_TOKEN is None and _tvdb_login() is None:
        return None
    for attempt in range(2):
        try:
            r = _tmdb_session.get(TVDB_BASE + path, params=params,
                                  headers={"Authorization": f"Bearer {_TVDB_TOKEN}"}, timeout=20)
            if r.status_code == 401 and attempt == 0:
                _TVDB_TOKEN = None
                if _tvdb_login() is None:
                    return None
                continue
            return r.json().get("data") if r.status_code == 200 else None
        except requests.RequestException:
            time.sleep(1)
    return None

# Force a TVDB series by its thetvdb.com slug (from the URL) when search mismatches.
SHOW_TVDB_OVERRIDES = {
    "Spider-Man: The Animated Series": "spider-man-1994",
}

def _tvdb_search_id(query):
    data = _tvdb_get("/search", query=query, type="series")
    if isinstance(data, list) and data:
        return data[0].get("tvdb_id") or data[0].get("id")
    return None

def _resolve_tvdb_id(show, cache):
    if show in SHOW_TVDB_OVERRIDES:
        slug = SHOW_TVDB_OVERRIDES[show]
        ck = "slug:" + slug
        if ck in cache["tvdb_shows"]:
            return cache["tvdb_shows"][ck]
        d = _tvdb_get(f"/series/slug/{slug}")
        tid = d.get("id") if isinstance(d, dict) else None
        cache["tvdb_shows"][ck] = tid
        return tid
    key = show.lower()
    if key in cache["tvdb_shows"]:
        return cache["tvdb_shows"][key]
    ym = _QYEAR.search(show)
    query = show[:ym.start()].strip() if ym else show
    tid = _tvdb_search_id(query)
    if tid is None and ":" in query:                     # retry on the base name
        tid = _tvdb_search_id(query.split(":")[0].strip())
    cache["tvdb_shows"][key] = tid
    return tid

def _tvdb_meta(show, season, ep, cache):
    if not ENABLE_TVDB:
        return "", ""
    tid = _resolve_tvdb_id(show, cache)
    if not tid:
        return "", ""
    ck = f"{tid}|{season}|{ep}"
    if ck in cache["tvdb_episodes"]:
        return _rec(cache["tvdb_episodes"][ck])
    ov = nm = ""
    for path in (f"/series/{tid}/episodes/default/eng", f"/series/{tid}/episodes/default"):
        data = _tvdb_get(path, season=season, episodeNumber=ep, page=0)
        eps = data.get("episodes") if isinstance(data, dict) else None
        if isinstance(eps, list) and eps:
            # exact match only: falling back to eps[0] stamped one special's name/synopsis on
            # every missing number (DBZ E40-45 "Christmas Tree of Might", Tenchi Universe S2)
            m = next((e for e in eps if e.get("seasonNumber") == season and e.get("number") == ep), None)
            if m is None:
                continue
            ov = (m.get("overview") or "").strip()
            if not nm:
                nm = (m.get("name") or "").strip()
            if ov:
                break
    cache["tvdb_episodes"][ck] = {"o": ov, "n": nm}
    return ov, nm

def _norm(name):
    return re.sub(r"[^a-z0-9]+", " ", (name or "").lower()).strip()

def _tvmaze_namemap(tid, cache):
    key = str(tid)
    if key in cache["tvmaze_namemap"]:
        return cache["tvmaze_namemap"][key]
    data = _tvmaze_get(f"/shows/{tid}/episodes")
    m = {}
    if isinstance(data, list):
        for e in data:
            nm = _norm(e.get("name")); sn = e.get("season"); num = e.get("number")
            if nm and sn and num:
                m.setdefault(nm, [sn, num])
    cache["tvmaze_namemap"][key] = m
    return m

def _tvdb_namemap(tid, cache):
    key = str(tid)
    if key in cache["tvdb_namemap"]:
        return cache["tvdb_namemap"][key]
    m = {}
    for page in range(10):                               # safety cap; 500 eps/page
        data = _tvdb_get(f"/series/{tid}/episodes/default/eng", page=page)
        eps = data.get("episodes") if isinstance(data, dict) else None
        if not eps:
            break
        for e in eps:
            nm = _norm(e.get("name")); sn = e.get("seasonNumber"); num = e.get("number")
            if nm and sn and num:
                m.setdefault(nm, [sn, num])
        if len(eps) < 100:
            break
    cache["tvdb_namemap"][key] = m
    return m

def _name_to_se(show, name, cache):
    """Match an episode NAME to its (season, number) via the show's episode list."""
    target = _norm(name)
    if not target:
        return None, None
    if ENABLE_TVMAZE:
        tid = _resolve_tvmaze_id(show, cache)
        if tid:
            se = _tvmaze_namemap(tid, cache).get(target)
            if se:
                return se[0], se[1]
    if ENABLE_TVDB:
        tid = _resolve_tvdb_id(show, cache)
        if tid:
            se = _tvdb_namemap(tid, cache).get(target)
            if se:
                return se[0], se[1]
    return None, None

def episode_meta(show, season, ep, cache):
    """(overview, name): first non-empty of each across sources. Cached; never raises."""
    if season is None:
        return None, None
    if show in LOOKUP_AS and season == 1:                       # "Digimon Adventure 02" S01 E03 -> 31654 S02 E03
        show, season = LOOKUP_AS[show]
    ov = nm = cut = ""
    def take(res):
        nonlocal ov, nm, cut
        o, n = res
        if o and not ov and not _looks_foreign(o):
            if _looks_cut(o): cut = cut or o            # source stopped mid-sentence: try the next source
            else: ov = o
        if n and not nm and not _PLACEHOLDER_EP.match(n.strip()): nm = n
        return bool(ov and nm)
    if take(_tmdb_meta(show, season, ep, cache)):                 return ov, nm
    if OMDB_KEY and take(_omdb_episode(show, season, ep, cache)):     return ov, nm   # IMDb, 2nd
    if ENABLE_TVMAZE and take(_tvmaze_meta(show, season, ep, cache)): return ov, nm
    if ENABLE_TVDB and take(_tvdb_meta(show, season, ep, cache)):     return ov, nm
    if season == 1: take(_absolute_meta(show, ep, cache))
    return (ov or cut or None), (nm or None)

def episode_overview(show, season, ep, cache):
    return episode_meta(show, season, ep, cache)[0]

# ── XML helpers ──
_XML_ILLEGAL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")
_LOCAL_IP = re.compile(r'^(https?://)?(192\.168\.|10\.|172\.(1[6-9]|2[0-9]|3[01])\.)')
HEADERS = {"User-Agent": "Mozilla/5.0 (compatible; WhiplashEPGBot/1.0)"}
# Full browser headers for servers that WAF-block bot user-agents (e.g. MistLive 403).
BROWSER_HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"),
    "Accept": "application/xml,text/xml,*/*;q=0.9",
    "Accept-Language": "en-US,en;q=0.9",
}

def _sanitize(text): return _XML_ILLEGAL.sub("", text)

def _strip_local_images(prog):
    for tag in ("icon", "image"):
        for elem in list(prog.findall(tag)):
            src = elem.get("src") or elem.text or ""
            if _LOCAL_IP.search(src.strip()): prog.remove(elem)
    return prog

def fetch_xml(url, headers=None):
    resp = requests.get(url, headers=headers or HEADERS, timeout=30); resp.raise_for_status()
    return ET.fromstring(_sanitize(resp.content.decode("utf-8-sig", errors="replace")))

def fetch_xml_safe(url, name, headers=None, tries=3):
    """Fetch a feed; retry (with a pause) when it errors OR comes back with no programmes -
    whiplash.cc sometimes serves an empty <tv> for a moment while it rebuilds its files."""
    for n in range(1, tries + 1):
        try:
            root = fetch_xml(url, headers=headers)
            if root.find("programme") is not None or n == tries:
                if root.find("programme") is None:
                    print(f"WARNING: {name} returned NO programmes after {tries} tries")
                return root
            print(f"  {name}: empty feed (try {n}/{tries}), retrying in 20s")
        except (ET.ParseError, requests.RequestException) as e:
            print(f"WARNING: {name} fetch/parse error ({e}) (try {n}/{tries})")
            if n == tries:
                print(f"WARNING: skipping {name} this run")
                return ET.fromstring("<tv></tv>")
        time.sleep(20)
    return ET.fromstring("<tv></tv>")

def _carry_over_empty(tv, old_path):
    """Any channel that came out EMPTY this run keeps its programmes from the last published
    guide (only ones that haven't finished yet), so a feed blip never blanks a channel.
    Returns the channel ids that were carried over."""
    have = {p.get("channel") for p in tv.findall("programme")}
    empty = [c.get("id") for c in tv.findall("channel") if c.get("id") not in have]
    if not empty or not os.path.exists(old_path):
        return []
    try:
        old = ET.parse(old_path).getroot()
    except ET.ParseError:
        return []
    now = datetime.now(timezone.utc).strftime("%Y%m%d%H%M%S")
    carried = []
    for cid in empty:
        keep = [p for p in old.findall("programme")
                if p.get("channel") == cid and (p.get("stop") or "")[:14] > now]
        for p in keep:
            tv.append(p)
        if keep:
            carried.append(f"{cid} ({len(keep)})")
    return carried

def _http_diag(name, status, hdrs):
    """Log why a fetch was refused (Cloudflare / IP block / auth) instead of guessing."""
    keys = ("server", "cf-ray", "cf-mitigated", "cf-cache-status", "retry-after",
            "www-authenticate", "x-sucuri-id")
    shown = {k: hdrs.get(k) for k in keys if hdrs.get(k)}
    print(f"  {name} HTTP {status} | {shown or 'no telltale headers'}")

def fetch_mist(url):
    """MistLive sits behind bot protection. Try a TLS-impersonating client (curl_cffi,
    real-Chrome handshake) first, then fall back to plain requests. Return root or <tv/>."""
    try:
        from curl_cffi import requests as creq
        r = creq.get(url, impersonate="chrome", timeout=30)
        if r.status_code == 200:
            print("  fetched via curl_cffi (chrome impersonation)")
            return ET.fromstring(_sanitize(r.content.decode("utf-8-sig", errors="replace")))
        _http_diag("MistLive(curl_cffi)", r.status_code, r.headers)
    except ImportError:
        print("  curl_cffi not installed - falling back to requests")
    except Exception as e:
        print(f"  curl_cffi attempt failed: {e}")
    try:
        r = requests.get(url, headers=BROWSER_HEADERS, timeout=30)
        if r.status_code == 200:
            return ET.fromstring(_sanitize(r.content.decode("utf-8-sig", errors="replace")))
        _http_diag("MistLive(requests)", r.status_code, r.headers)
    except (ET.ParseError, requests.RequestException) as e:
        print(f"  requests attempt failed: {e}")
    print("WARNING: MistLive unavailable - skipping MistLive this run")
    return ET.fromstring("<tv></tv>")

def add_channels(tv, chan_map, logos):
    for _, (local_id, display) in chan_map.items():
        if tv.find(f"./channel[@id='{local_id}']") is not None: continue
        ch = ET.SubElement(tv, "channel", {"id": local_id})
        ET.SubElement(ch, "display-name").text = display
        if local_id in logos: ET.SubElement(ch, "icon", {"src": logos[local_id]})

_ONSCR_SPACE = re.compile(r"\bS(\d+)E(\d+)")

def _space_onscreen(prog):
    """Reformat onscreen episode-num 'SxxEyy' -> 'Sxx Eyy' (xmltv_ns left untouched)."""
    for en in prog.findall("episode-num"):
        if en.get("system") == "onscreen" and en.text:
            en.text = _ONSCR_SPACE.sub(r"S\1 E\2", en.text)

# Fixed descriptions for Whiplash-feed programmes that arrive without one (by title).
WL_FIXED_DESC = {
    # nightly off-air gap on the whiplash channel
    "OFF-AIR": "I AM NOT AWAKE RIGHT NOW"
               "\n\n"
               "I AM GETTING SOME BEAUTY SLEEP"
               "\n\n"
               "I'LL BE BACK SOON",
}

def _add_fixed_desc(prog):
    """Give a feed programme a fixed <desc> (placed right after title/sub-title) if it has none."""
    text = WL_FIXED_DESC.get((prog.findtext("title") or "").strip())
    if not text or prog.find("desc") is not None:
        return
    d = ET.Element("desc", {"lang": "en"}); d.text = text
    pos = 0
    for i, ch in enumerate(list(prog)):
        if ch.tag in ("title", "sub-title"): pos = i + 1
    prog.insert(pos, d)

# Off-air fillers in the Whiplash feed: consecutive filler slots are merged, then
# retitled / described. "block_h" splits the merged run into blocks of that many hours
# (aligned to 00:00/12:00 UTC for 12); None keeps one block per run.
WL_FILLER_MERGE = {
    "whiplashwindowtv": {"match": "programmes start at 6am",
                         "title": "Programmes start at 6AM",       # British channel: British spelling
                         "desc":  "We'll be back at 6AM.",
                         "block_h": None},
    "whiplashcinema":   {"match": ("programming has been suspended", "channel off-air"),   # Dec 2026 wording
                         "title": "Channel Off-Air",
                         "desc":  "Programming on Whiplash Cinema is currently suspended."
                                  "\n\n"
                                  "We hope to return in a hopefully much improved state soon.",
                         "block_h": 12},
}

def _wl_t(s):
    """feed time -> naive UTC (the feed now carries local offsets like -0500, not just +0000)"""
    s = s.strip()
    if len(s) > 14 and s[14:].strip():
        return datetime.strptime(s[:20].replace("  ", " "), "%Y%m%d%H%M%S %z").astimezone(timezone.utc).replace(tzinfo=None)
    return datetime.strptime(s[:14], "%Y%m%d%H%M%S")
def _wl_s(dt): return dt.strftime("%Y%m%d%H%M%S") + " +0000"

def _merge_fillers(local_id, progs):
    cfg = WL_FILLER_MERGE.get(local_id)
    if not cfg:
        return progs
    keys = cfg["match"] if isinstance(cfg["match"], tuple) else (cfg["match"],)
    is_fill = lambda p: any(k in (p.findtext("title") or "").lower() for k in keys)
    # real programmes the feed lays ON TOP of its off-air filler (Dec 2026: Whiplash Cinema's daily
    # movie sits inside a 24/7 off-air block) - the filler is cut around them, never overlaps
    real = sorted((_wl_t(p.get("start")), _wl_t(p.get("stop"))) for p in progs if not is_fill(p))
    def _minus_real(x, y):
        segs = [(x, y)]
        for ra, rb in real:
            segs = [s for sa, sb in segs for s in ((sa, min(sb, ra)), (max(sa, rb), sb)) if s[1] > s[0]]
        return [(sa, sb) for sa, sb in segs if (sb - sa).total_seconds() >= 60]
    out, i = [], 0
    while i < len(progs):
        if not is_fill(progs[i]):
            out.append(progs[i]); i += 1; continue
        j = i
        while j + 1 < len(progs) and is_fill(progs[j + 1]) and progs[j + 1].get("start") == progs[j].get("stop"):
            j += 1
        a, b = _wl_t(progs[i].get("start")), _wl_t(progs[j].get("stop"))
        title = cfg["title"] or (progs[i].findtext("title") or "").strip()
        cuts = [a]
        if cfg["block_h"]:
            step = timedelta(hours=cfg["block_h"])
            nxt = a.replace(hour=0, minute=0, second=0) + step
            while nxt <= a: nxt += step
            while nxt < b: cuts.append(nxt); nxt += step
        cuts.append(b)
        for x0, y0 in zip(cuts, cuts[1:]):
          for x, y in _minus_real(x0, y0):
            np = ET.Element("programme", {"start": _wl_s(x), "stop": _wl_s(y), "channel": local_id})
            ET.SubElement(np, "title", {"lang": "en"}).text = title
            ET.SubElement(np, "desc", {"lang": "en"}).text = cfg["desc"]
            out.append(np)
        i = j + 1
    return out

# Title renames on the copied whiplash.cc channels (applied before the gap-fill lookups)
WL_TITLE_RENAME = {
    "The Transformers": "The Transformers (1984)",   # Window TV: the G1 cartoon; the year also steers TMDB
    "CHANNEL OFF-AIR": "Channel Off-Air",            # Whiplash Cinema filler: no block capitals
    "Bangers and Cash": "Bangers & Cash",             # official title (Window TV)
}

# Window TV's off-air placeholder: "..programmes start at 5pm GMT" -> tidy title + a blurb (Taqi's text).
_WL_START_AT = re.compile(r"^[.\s]*programmes start at (\d{1,2})(?::(\d\d))?\s*([ap]m)(?:\s*GMT)?\.?$", re.I)

def _wl_rename(prog):
    t = prog.find("title")
    if t is not None and t.text and t.text.strip() in WL_TITLE_RENAME:
        t.text = WL_TITLE_RENAME[t.text.strip()]
    m = _WL_START_AT.match(t.text or "") if t is not None else None
    if m:
        h, mm, ap = m.group(1), m.group(2), m.group(3).lower()
        t.text = f"Programmes Start at {h}{':' + mm if mm else ''} {ap.upper()} GMT"
        _set_desc(prog, f"Window TV will return at {h}{':' + mm if mm else ''}{ap} GMT.")

NOW_YEAR = datetime.now(timezone.utc).year
_WL_DOTTED = re.compile(r"^[\w'&!,:-]+(?:\.[\w'&!,:-]+)+$")    # "Edward.Scissorhands" (file-name titles)
_WL_ABS_PREFIX = re.compile(r"^\s*E\d{1,3}\s+")                # "E63 The revenege of bruticus"

def _set_desc(prog, text):
    """Set a programme's description: fill an empty <desc>, or add one after title/sub-title."""
    d = prog.find("desc")
    if d is None:
        d = ET.Element("desc", {"lang": "en"})
        pos = max([i + 1 for i, ch in enumerate(list(prog)) if ch.tag in ("title", "sub-title")] or [0])
        prog.insert(pos, d)
    d.text = text

def _wl_set_se(prog, season, ep):
    for en in list(prog.findall("episode-num")):
        prog.remove(en)
    pos = max([i + 1 for i, ch in enumerate(list(prog)) if ch.tag in ("title", "sub-title", "desc")] or [1])
    pairs = [("onscreen", f"S{season:02d} E{ep:02d}")]
    if season >= 1:                                   # specials (S00): no xmltv_ns, "-1" is invalid
        pairs.insert(0, ("xmltv_ns", f"{season - 1}.{ep - 1}.0/1"))
    for system, text in pairs:
        el = ET.Element("episode-num", {"system": system}); el.text = text
        prog.insert(pos, el)

def _tmdb_namemap(show, cache):
    """{normalized episode name: [season, ep]} from TMDB's season lists (seasons 1+)."""
    if not TMDB_KEY:
        return {}
    sid = _resolve_show_id(show, cache)
    if not sid:
        return {}
    store = cache.setdefault("tmdb_namemap", {})
    if str(sid) in store:
        return store[str(sid)]
    m = {}
    info = _tmdb_get(f"/tv/{sid}", language=TMDB_LANG) or {}
    for sn in range(1, int(info.get("number_of_seasons") or 0) + 1):
        data = _tmdb_get(f"/tv/{sid}/season/{sn}", language=TMDB_LANG) or {}
        for e in data.get("episodes") or []:
            nm = _norm(e.get("name")); num = e.get("episode_number")
            if nm and num:
                m.setdefault(nm, [sn, num])
    store[str(sid)] = m
    return m

def _wl_name_match(show, name, cache):
    """(season, ep) for an episode name, typo-tolerant ("The god gabit" -> The God Gambit).
    TVmaze's episode list first, TMDB's season lists as backup."""
    for m in (_wl_tvmaze_map(show, cache), _tmdb_namemap(show, cache)):
        se = _wl_match_in(m, name)
        if se:
            return se
    return None

def _wl_tvmaze_map(show, cache):
    if not ENABLE_TVMAZE:
        return {}
    tid = _resolve_tvmaze_id(show, cache)
    return _tvmaze_namemap(tid, cache) if tid else {}

def _wl_match_in(m, name):
    if not m:
        return None
    strip_the = lambda x: re.sub(r"^the ", "", x)
    want = strip_the(_norm(name))
    keys = {strip_the(k): k for k in m}
    hit = keys.get(want) or next(iter(difflib.get_close_matches(want, list(keys), n=1, cutoff=0.85)), None)
    if hit and hit in keys:
        hit = keys[hit]
    return tuple(m[hit]) if hit in m else None

def _wl_fill_gaps(prog, cache):
    """whiplash.cc channels are copied as-is; only programmes the feed sends WITHOUT a description
    are touched. Films: file-name titles cleaned ("The.Grand.Budapest.Hotel"), year added, TMDB
    overview. Episodes: a junk "E63 " prefix dropped, the name matched (typos allowed) to fix the
    name and S/E ("S02 E00") from TVmaze's list, then the text looked up TMDB first (house order)."""
    if (prog.findtext("desc") or "").strip() or cache is None:
        return False
    t_el, s_el = prog.find("title"), prog.find("sub-title")
    title = (t_el.text or "").strip() if t_el is not None else ""
    if not title:
        return False
    sub = (s_el.text or "").strip() if s_el is not None and s_el.text else ""
    desc = None
    if not sub and prog.find("episode-num") is None:              # a film
        dotted = bool(_WL_DOTTED.match(title))
        clean = title.replace(".", " ") if dotted else title
        # year(s) already in the title: "(2009)" anywhere at the end, or a bare file-name year
        # ("The.Grand.Budapest.Hotel.2014"); a bare year in a real title stays ("Blade Runner 2049")
        yr_tail = r"(?:\s*\(((?:19|20)\d\d)\))+" if not dotted else r"(?:\s*\(?((?:19|20)\d\d)\)?)+"
        m = re.match(rf"^(.*?){yr_tail}\s*$", clean)
        base, feed_year = (m.group(1).strip(" ."), m.group(2)) if m and m.group(1).strip(" .") else (clean, None)
        if feed_year and int(feed_year) > NOW_YEAR + 1:
            base, feed_year = clean, None
        year, ov = _movie_meta(f"{base} ({feed_year})" if feed_year else base, cache)
        year = year or feed_year
        t_el.text = f"{base} ({year})" if year else base             # exactly one "(YYYY)"
        desc = ov
    elif sub:
        name = _WL_ABS_PREFIX.sub("", sub)
        se = _wl_name_match(title, name, cache)
        if se:                                                    # TVmaze numbering == TMDB's (checked:
            ov, nm = episode_meta(title, se[0], se[1], cache)    # Transformers S2) -> TMDB, OMDb, TVmaze, TVDB
            nm = re.sub(r"\s*[-\u2013:]?\s*\bpt\.?\s*(\d{1,2})\s*$", r": Part \1", (nm or name).strip(), flags=re.I)
            s_el.text = norm_parts(nm)                            # house rule: "(2)" / "pt. 2" -> ": Part 2"
            _wl_set_se(prog, se[0], se[1])
            desc = ov
        else:
            s_el.text = name
            ns = next((e.text for e in prog.findall("episode-num") if e.get("system") == "xmltv_ns"), "") or ""
            mm = re.match(r"\s*(\d+)\s*\.\s*(\d+)", ns)          # feed S/E is real (not "S02 E00")
            if mm:
                desc = episode_meta(title, int(mm.group(1)) + 1, int(mm.group(2)) + 1, cache)[0]
            if not desc:
                print(f"  WHIPLASH gap-fill: no match for {title} | {name}")
    if desc:
        _set_desc(prog, _em_dash(_tidy_text(desc)))   # our own lookup text: full house tidy (feed text stays as sent)
        return True
    return False

TRANSFORMERS_1984 = {   # Window TV: IMDb episode list (tidied); (season, ep): (name, desc)
    (1, 1): ("More Than Meets the Eye: Part 1", "As the Energon supply runs low on the planet Cybertron, the Autobots leave to find a new energy source. Their enemies, the Decepticons, follow. After a vicious battle in space, both of their ships crash-land on Earth."),
    (1, 2): ("More Than Meets the Eye: Part 2", "The Decepticons attempt to gather every amount of energy that they can, from Earth, in order to head back to Cybertron. Along with their new human allies, the Autobots attempt to stop them from plundering Earth's resources."),
    (1, 3): ("More Than Meets the Eye: Part 3", "The Autobots make one last stand to stop the Decepticons from returning to Cybertron."),
    (1, 4): ("Transport to Oblivion", "Shockwave creates a new space bridge to transport the Decepticons back to Cybertron. But it's dangerous. To test it out, the Decepticons capture Bumblebee and Spike."),
    (1, 5): ("Roll for It", "The Decepticons go after the Anti-Matter Formula in order to gain ultimate power. The laboratory scientist sends the formula to a young genius named Chip. The Autobots must keep him and the formula safe."),
    (1, 6): ("Divide and Conquer", "Optimus sacrifices himself to protect the humans. To repair him, the Autobots need an extra cos-matron from Wheeljack's lab on Cybertron. Can they get it in time before the Decepticons act on their advantage?"),
    (1, 7): ("S.O.S. Dinobots", "After finding dinosaur bones hidden near their base, the Autobots decide to create mechanical dinosaurs called the Dinobots."),
    (1, 8): ("The Ultimate Doom: Part 1 - Brainwash", "The Decepticons have Dr. Archeville create a hypnotic chip, which they plant into Spike's dad, Sparkplug. With Sparkplug under their control, the Decepticons get ready to create a new space bridge to bring Cybertron to Earth."),
    (1, 9): ("The Ultimate Doom: Part 2 - Search", "With Cybertron inside Earth's orbit, the Earth starts to erupt into chaos. The Decepticons gather more human slaves to prepare to send their Energon cubes to Cybertron. While the Dinobots protect Earth, the Autobots head for Cybertron."),
    (1, 10): ("The Ultimate Doom: Part 3 - Revival", "Wheeljack creates a gadget with the ability to cancel out the hypnotic chips. With Sparkplug back, and all other humans free, the Autobots' next problem is getting Cybertron back into space."),
    (1, 11): ("War of the Dinobots", "A meteor crashes on Earth and the Decepticons want its power. But with the Dinobots guarding it, they can't get to it. Megatron tries to trick the Dinobots to betray the Autobots."),
    (1, 12): ("Countdown to Extinction", "Starscream kidnaps Dr. Archeville and forces him to take him to his secret laboratory. Starscream plans to blow up the lab's ultimate power source in order to destroy Earth and claim the universe's ultimate power for himself."),
    (1, 13): ("Fire in the Sky", "While draining the Earth of its heat down at the Arctic Circle, the Decepticons stumble across an old friend of Starscream's, Skyfire, frozen in the ice. But will Skyfire be able to do what is right?"),
    (1, 14): ("Heavy Metal War", "Megatron challenges Optimus to a battle in which the loser and his team are exiled from Earth forever."),
    (1, 15): ("Fire on the Mountain", "The Decepticons invade an ancient temple, in Peru, to find the Crystal of Power. The Autobots must stop them before the Decepticons destroy the nearby village."),
    (1, 16): ("A Plague of Insecticons", "The Autobots and Decepticons investigate reports of a new group of giant robots in the form of insects."),
    (2, 1): ("Autobot Spike", "After a vicious battle with the Decepticons, Spike is seriously injured. The Autobots use Sparkplug's new invention, Autobot X, as a body for Spike's mind until his human body can recover. But the side effects could be disastrous."),
    (2, 2): ("The Immobilizer", "Wheeljack's new invention, the immobilizer, freezes anything that it's pointed at. Now Megatron wants it for his own."),
    (2, 3): ("Dinobot Island: Part 1", "The Dinobots are destroying the Autobot base because there is no room for them to train. Bumblebee and Powerglide find a mysterious prehistoric island and believe it will be the perfect home for the Dinobots."),
    (2, 4): ("Dinobot Island: Part 2", "When the Decepticons begin to steal the energy from Dinobot Island, time warps begin to appear all over the world releasing more prehistoric civilizations into modern times."),
    (2, 5): ("Traitor", "The Decepticons steal the Electro Cells from the research center and plan to use them to create energon cubes. When Mirage tries to stop them on his own, Cliffjumper begins to think that Mirage is a Decepticon spy."),
    (2, 6): ("Enter the Nightbird", "Dr. Fujiyama has created a ninja robot called Nightbird. When the Decepticons steal her, the Autobots must try to rescue Nightbird without harming her."),
    (2, 7): ("Changing Gears", "The Decepticons set up a trap for the Autobots and kidnap Gears. Now, with Gears as his slave, Megatron creates a solar needle in order to steal the sun's energy. But the consequences could be disastrous."),
    (2, 8): ("A Prime Problem", "Megatron creates an Optimus Prime clone to lure the Autobots into a crevasse of Korlonium Crystals set to explode on contact."),
    (2, 9): ("Atlantis, Arise!", "The Decepticons discover an underwater city in the middle of the Atlantic Ocean and make friends with its people. Now they're out to destroy the surface world."),
    (2, 10): ("Attack of the Autobots", "While distracting the Autobots with a surprise attack, Megatron secretly sets a trap inside their base that will force the Autobots to do his bidding."),
    (2, 11): ("Microbots", "Megatron recovers the Heart of Cybertron from an ancient spaceship and uses its power on the Autobots. Perceptor suggests using his shrink ray to enter Megatron's body and steal the Heart."),
    (2, 12): ("The Master Builders", "Grapple has dreamed of building a solar tower to collect energy from the sun. To achieve this dream, he rashly allies himself with the Constructicons."),
    (2, 13): ("The Insecticon Syndrome", "The Insecticons return and attack the nova power plant in order to get enough energy to seize the defense computer at Iron Mountain."),
    (2, 14): ("Day of the Machines", "Megatron reprograms the human-built supercomputer TORQ III with his own personality and has it controlling machines of all types by using Remote Control Circuit Linker cards."),
    (2, 15): ("Megatron's Master Plan: Part 1", "The Decepticons convince the humans that the Autobots are the true enemies, with the help of a greedy candidate for mayor, named Sean Burger."),
    (2, 16): ("Megatron's Master Plan: Part 2", "With the Autobots destroyed by the sun, the Decepticons claim the Earth for their own and make the humans into their slaves."),
    (2, 17): ("Auto Berserk", "While the Autobots try to protect the Mega-Faider, Red Alert becomes damaged and starts believing the Autobots are plotting against him. Starscream plans to use this to his own advantage."),
    (2, 18): ("City of Steel", "Megatron has decided to turn New York City into New Cybertron. Optimus Prime is captured, and his body is made into multiple parts of the city's defense system."),
    (2, 19): ("Desertion of the Dinobots: Part 1", "When Autobots and Decepticons both begin to suffer from violent mechanical breakdowns, the cure for the condition is discovered on Cybertron. The Autobots' only hope for survival lies with the unaffected Dinobots. But Grimlock sees the crisis as an opportunity to rebel against Optimus Prime's leadership."),
    (2, 20): ("Desertion of the Dinobots: Part 2", "With the Dinobots captured by Shockwave, and the Autobots' malfunctioning reaching terminal levels, Spike and Carly must fight their way through the bowels of Cybertron to acquire the coveted Cybertonium element before all the Earth Transformers are rendered inoperable."),
    (2, 21): ("Blaster Blues", "When the Decepticons hijack Earth's airwaves, the music-loving Autobot Blaster is the only one who can stop them."),
    (2, 22): ("A Decepticon Raider in King Arthur's Court", "Starscream accidentally activates a time machine that throws both Autobots and Decepticons back into medieval times."),
    (2, 23): ("The God Gambit", "After a battle in space, Cosmos lands on a planet inhabited by superstitious beings. The Decepticons follow and Astrotrain convinces the natives that he is a god."),
    (2, 24): ("The Core", "The Decepticons endanger the Earth by drilling into its core to tap into the planet's geothermal energy. In order to stop them, the Autobots must hijack and reprogram Devastator."),
    (2, 25): ("Make Tracks", "After an accident, Tracks makes a human friend named Raoul. The two of them discover a Decepticon plot to turn cars in New York City into an army serving Megatron."),
    (2, 26): ("The Autobot Run", "While the Autobots perform stunts and race for charity, Megatron attacks them with a weapon that can freeze Transformers in their vehicle form."),
    (2, 27): ("The Golden Lagoon", "The Decepticons coat themselves with electrum that they find in a golden lagoon. They become impervious to laser fire and attack the Autobots."),
    (2, 28): ("Quest for Survival", "To combat the growing number of Insecticons on Earth, Cosmos is sent off-world to retrieve a robotic insecticide. When he returns, he carries with him a robotic plant that grows out of control."),
    (2, 29): ("The Secret of Omega Supreme", "Omega Supreme used to be very different. He tells a story back when Autobots and Decepticons lived peacefully together. He remembers the friendship he had with the Constructicons. And the fateful day that changed everything."),
    (2, 30): ("Child's Play", "Autobots and Decepticons are transported to a world where they are no larger than children's toys."),
    (2, 31): ("The Gambler", "After the Autobots are captured by an alien named Bosch, Smokescreen agrees to go to a gambling asteroid in an effort to win them back."),
    (2, 32): ("The Search for Alpha Trion", "Optimus Prime travels to Cybertron to rescue Elita One, the leader of the female Autobots."),
    (2, 33): ("Auto-Bop", "Tracks and Blaster team up with Raoul and discover a Decepticon plot to take over people's minds at a nightclub."),
    (2, 34): ("Prime Target", "A wealthy and eccentric big game hunter named Lord Chumley attempts to capture Optimus Prime in order to complete his collection of exotic trophies."),
    (2, 35): ("The Girl Who Loved Powerglide", "Spoiled heiress Astoria inherits the tech company of her deceased father, and when the Decepticons try to capture her Powerglide rescues her, and she falls in love with him."),
    (2, 36): ("Triple Takeover", "Astrotrain and Blitzwing manipulate Starscream into helping them sideline Megatron so they can lead the Decepticons."),
    (2, 37): ("Sea Change", "Seaspray and Bumblebee go to save an aquatic world and its natives from Decepticon dictatorship. Seaspray falls in love with a native during the adventure."),
    (2, 38): ("Hoist Goes Hollywood", "After stumbling upon a film shoot, Hoist is hired to play a role in an action movie."),
    (2, 39): ("The Key to Vector Sigma: Part 1", "Megatron wants to challenge the Autobots on the road, so he builds the Stunticons. But he needs Vector Sigma, the main computer on Cybertron to give them life. Now he must find the Key that will allow him to reactivate Vector Sigma."),
    (2, 40): ("The Key to Vector Sigma: Part 2", "In response to the Stunticons, Optimus builds the Aerialbots. Megatron still has the key to Vector Sigma, and discovers that it has unexpected powers on Earth."),
    (2, 41): ("Aerial Assault", "The Aerialbots go to a Middle Eastern country to look for clues behind a series of aircraft thefts."),
    (2, 42): ("Masquerade", "The Autobots secretly pose as Stunticons in an effort to discover Megatron's secret plans."),
    (2, 43): ("Trans-Europe Express", "Megatron searches for the powerful Pearl of Bahoudin while the Autobots race in the Europa 2000 for charity."),
    (2, 44): ("War Dawn", "Some Aerialbots start to have doubts about their cause, some have started to admire Megatron, and are thinking of switching sides. They get pulled into a time warp, and end up on Cybertron, before the current war began. They will discover more about Megatron, and the origin of one of their own."),
    (2, 45): ("Cosmic Rust", "Megatron gets hit by some meteor fragments. The areas that were hit begin to rust. The Decepticons capture Perceptor to find a cure for their leader. But once cured, Megatron hatches a scheme to infect the Autobots with Cosmic Rust."),
    (2, 46): ("Kremzeek!", "A surge of electricity comes alive and Megatron decides to unleash it on the Autobots. The living electric then tears through almost every Autobot and makes them go bezerko."),
    (2, 47): ("Starscream's Brigade", "After being exiled from the Decepticons, Starscream frees five Cybertronian criminals from prison and re-purposes them into his own troops, the Combaticons. With these new warriors at his command, he challenges Megatron for control of the Decepticons."),
    (2, 48): ("The Revenge of Bruticus", "Seeking revenge against Autobot and Decepticon alike, the Combaticons hijack the Space Bridge and use it to alter Earth's orbit, putting it on a collision course with the Sun. With the only means to get off-world damaged in battle, Optimus Prime and Megatron must race against time to stop the Combaticons before the Earth is destroyed."),
    (2, 49): ("B.O.T.", "College students build their own robot and unknowingly use a Decepticon part, causing chaos. Megatron gets Swindle to reassemble the Combaticons after a battle, but uses a time bomb as motivation."),
    (3, 1): ("Five Faces of Darkness: Part 1", "A year after assuming leadership of the Autobots, Rodimus Prime hosts an intergalactic sporting event, which falls victim to an attack, resulting in the abduction of Spike Witwicky, Kup, and Ultra Magnus. Rodimus is quick to blame the Decepticons, who are divided and weakened by the loss of their leader, Galvatron. But Galvatron's fellow reformatted Decepticons, Scourge and Cyclonus, may have found a way to restore their leader to power. The real culprit may be a new face, but one with a link to the histories of both Autobot and Decepticon, manipulating both sides to take their own revenge."),
    (3, 2): ("Five Faces of Darkness: Part 2", "Rodimus Prime devises a plan to rescue Ultra Magnus, Kup, and Spike from the Quintessons, even as he attempts to probe their connection to the Autobots' past. Meanwhile, the Decepticons revive Galvatron and restore him to full strength."),
    (3, 3): ("Five Faces of Darkness: Part 3", "After escaping Quintessa, the Autobots are stranded on the interstellar garbage dump, Goo 8739B. As they attempt to find a way off world, the Quintessons forge an uneasy alliance with the Decepticons."),
    (3, 4): ("Five Faces of Darkness: Part 4", "Rodimus Prime goes on a \"vision quest\" inside the Matrix to learn the Quintessons' true role in the Transformers' origins. Meanwhile, Galvatron plans a two-pronged attack on Cybertron and Earth with his newest creation: Trypticon."),
    (3, 5): ("Five Faces of Darkness: Part 5", "Titans clash as the Autobots and Decepticons battle for control of Cybertron, while Trypticon and Metroplex duel on Earth. And in the shadows, the Quintessons prepare their sinister endgame that will destroy them all."),
    (3, 6): ("The Killing Jar", "A Quintesson scientist kidnaps Ultra Magnus, Wreck-Gar, Cyclonus, and Captain Faireborn for a series of twisted experiments. But greater concerns arise when the scientist's ship is damaged in an ion storm, causing it to drift helplessly through space."),
    (3, 7): ("Chaos", "In his younger days, Kup experienced his greatest personal failure when he encountered the alien monster known as Chaos. The beast's unique crystals are the deadliest element in the galaxy, attracting the attention of Galvatron, who plans to use them against the Autobots. When a human space station is destroyed, Kup is sent spiraling irrevocably toward a second confrontation with Chaos."),
    (3, 8): ("Dark Awakening", "Several Autobots seek shelter to make repairs to their ship and find a Mausoleum they built for their casualties. They discover that Optimus Prime is no longer in his tomb, they find him alive, trying to build an escape shuttle. Rodimus happily hands the Matrix back to Optimus, but their former leader is not himself. Soon they'll discover who brought Optimus back and why."),
    (3, 9): ("Starscream's Ghost", "After being exiled from the Decepticons, Octane has become a smuggler. While being hunted by the Sweeps, he inadvertently awakens the \"ghost\" of Starscream, who possesses Cyclonus and starts plotting his revenge."),
    (3, 10): ("Thief in the Night", "While the Autobots believe him destroyed by Metroplex, Trypticon secretly regains his strength in the Socialist Democratic Federated Republic of Carbomya. With the help of the renegade triple-changer Octane the Decepticon duo glut themselves on super-energon refined from Carbomyan oil, prolonging their stay by appeasing the African nation's ruler Abdul Fakadi with an ongoing supply of stolen monuments from around the world. Galvatron and the Decepticons discover Trypticon's location and attempt to take over Carbomya outright, but the Autobots come to the rescue with the aid of the mighty Metroplex."),
    (3, 11): ("Forever Is a Long Time Coming", "The Autobots find an asteroid where Quintessons have made a time window back to the rebellion on Cybertron. The window is damaged in battle and several Autobots are trapped in the past while Alpha Trion is brought into the present."),
    (3, 12): ("Surprise Party", "Daniel and Wheelie want to throw Ultra Magnus a surprise birthday party, but his creation date is unknown. They go in search of a missing storage asteroid containing Autobot archives, but are captured by Scourge and Cyclonus."),
    (3, 13): ("Madman's Paradise", "Daniel and Grimlock fall through an old Quintesson portal into another world. They meet a red wizard who seeks to use Grimlock against the forces of his enemy the Golden One. The Autobots learn of their absence and send in a rescue team."),
    (3, 14): ("Carnage in C-Minor", "The Decepticons discover a world where the people speak in music. Galvatron wants to find three of them so that their combined harmony can be used to destroy Autobots."),
    (3, 15): ("Fight or Flee", "Weakened from battle, Cyclonus and Scourge escape through a mysterious space anomaly. After crashing on a planet, they are nursed to health by the pacifist robotic inhabitants, and take over their world."),
    (3, 16): ("Webworld", "Cyclonus is concerned about Galvatron's mental and emotional state and takes him to a planet where he can get treatment."),
    (3, 17): ("Ghost in the Machine", "In an effort to get his body back, Starscream's ghost possesses Scourge and makes a deal with Unicron to perform three tasks."),
    (3, 18): ("The Dweller in the Depths", "The Quintessons trick the Decepticons into unleashing an underground trans-organic creature developed on Cybertron in the years before the Transformers."),
    (3, 19): ("Nightmare Planet", "The Quintessons create a device that makes Daniel's nightmares attack both Autobots and Decepticons."),
    (3, 20): ("The Ultimate Weapon", "First Aid quits the Autobots over his pacifism. This becomes a problem when Trypticon attacks a malfunctioning Metroplex."),
    (3, 21): ("The Quintesson Journal", "The alien worlds Xetaxxis and Lanarq have been at war for thousands of years, and will destroy each other within a generation unless Rodimus Prime can convince their leaders to sue for peace. The Quintessons have been manipulating the conflict for personal gain, and have misplaced a journal that incriminates them. The Autobots must retrieve the journal before the peace talks break down, but the Decepticons are also seeking to acquire it."),
    (3, 22): ("The Big Broadcast of 2006", "The Quintessons invade the planet Junkion and use subliminal messaging tactics to convince the Junkions to be efficient and tidy...and that all other races are their enemies. When the transmitter sending out the messages is damaged in a battle between the Autobots and Decepticons, the Junkions decide to send their message across the galaxy, leading to warfare erupting on numerous planets..."),
    (3, 23): ("Only Human", "Criminals get help from a mysterious person called \"Snake.\" He has a device which transfers the personalities of Rodimus, Springer, and Arcee into human bodies. The criminals take the Transformers' bodies on a crime spree. The human Autobots must find a way to get their bodies back. Watch for a surprising twist for the masked person known as \"Snake.\""),
    (3, 24): ("Grimlock's New Brain", "While fighting the Decepticons, Grimlock bites some controls. The feedback boosts Grimlock's intelligence. When many of the Autobots are captured, Grimlock builds the Technobots, and makes a sacrifice so that his new creations will be better suited to fight the Terrorcons."),
    (3, 25): ("Money Is Everything", "Captain Marissa Faireborn and the Technobots run afoul of a smuggler named Dirk Manus who is working with the Quintessons."),
    (3, 26): ("Call of the Primitives", "Autobots and Decepticons with animal modes are summoned to battle an energy being named Tornedron."),
    (3, 27): ("The Burden Hardest to Bear", "Rodimus is having problems with all the responsibilities that come with being a leader. He is attacked by Decepticons who manage to take the Matrix from him, transforming him back into Hot Rod. The Autobots want to go after the Decepticons right away to get the Matrix back. But Hot Rod isn't as anxious. Scourge tries to give the Matrix to Galvatron, but it doesn't work for him, Scourge uses the Matrix on himself, and becomes more powerful, and attacks Galvatron, and then goes on a rampage. Hot Rod witnesses a sensei training a student, and learns a valuable lesson, and realizes what he has to do."),
    (3, 28): ("The Face of the Nijika", "A clash with Autobots forces Quintessons to flee. A Quadrant Lock is the Quintessons' only possible refuge, but things go very wrong. The Autobots and the Quintessons find themselves unable to exit the Quadrant Lock the way they entered, and they aren't alone. It turns out that the entire planet Zimojin has spent thousands of years there because of the Quintessons. Naturally, the Zimojins still hold quite a grudge. The key to escape for all ultimately lies in Perceptor, but Katsudan inadvertently gives him trouble first."),
    (3, 29): ("The Return of Optimus Prime: Part 1", "A group of scientists find the body of Optimus Prime, and some spores that bring out aggressive tendencies with whomever makes contact with it. The scientists have a grudge against the Autobots, and use Optimus's body to lure them into a trap. As the spores spread through the Autobots and Decepticons, Rodimus orders Sky Lynx to find a Quintesson in a desperate attempt to bring Optimus Prime back to life."),
    (3, 30): ("The Return of Optimus Prime: Part 2", "The spores have spread across the galaxy. Optimus hopes to find a cure in the Matrix, which is inside Rodimus Prime, but Rodimus has been infected by the spores. Optimus must find a way to get the Matrix without becoming infected."),
    (4, 1): ("The Rebirth: Part 1", "Some Autobots are captured. The remaining Autobots team up with some rebels to free their friends; the rebels know all the weaknesses of their enemies' machines. They merge with the Autobots to become Headmasters to free their friends."),
    (4, 2): ("The Rebirth: Part 2", "The HIVE forms an alliance with the Decepticons. Cyclonus allows the HIVE to modify the heads of the Animal Decepticons, so they can become Headmasters. The remaining Decepticons offer their weapons to become Targetmasters. After they face the Autobots, the rescued Autobots become Targetmasters."),
    (4, 3): ("The Rebirth: Part 3", "Optimus and Galvatron find out how their respective groups have been modified. Optimus welcomes his newfound allies, While Galvatron wants nothing to do with them."),
}

# Top Gear specials (TMDB season 0), matched by the feed's sub-title. S/E -> S00 E<n>.
TOPGEAR_SPECIALS = {
    4: ('Stars In Fast Cars', "The Top Gear special feature for Sports Relief, first broadcast on 10 July 2004. Top Gear's Jeremy Clarkson went bumper to bumper with Jodie Kidd, Alan Davies, Patrick Kielty, Darren Jordan and Jimmy Carr in a series of tyre-screechingly fast paced challenges designed to test their pedal power to the max. Among the highlights were a classic car race around the circuit, car-skittles and a double-decker banger challenge. Richard Hammond and James May presided over the action and offered their usual critique on contestants' skill levels."),
    8: ('Best of: The Special Guests', 'Carr: Jimmy Carr takes us on a short tour of the Top Gear production offices, green room, make-up, etc. Challenge: Clarkson, in an Audi RS4, vs. speed mountain-climbers, at a gorge in France, from Series 7, Episode 2. Carr: Jimmy tours The Stig\'s room, then goes to the track, where Walliams is doing his laps, and interview The Stig. Challenge: Hammond joins Sabine Schmitz at the Nürburgring, where she attempts a lap of less than ten minutes, in a Transit van, from Series 6, Episode 7. Carr: Jimmy tours the car park, commenting on the cars held therein. He then interviews May, who relates a tale of being "the other guy". Challenge: Clarkson drives the Mercedes SLK55 AMG and Porsche Boxster S around a deserted village, whilst being shot at be an elite 8-man sniper squadron, from Series 6, Episode 5. Reviews: Hamster and Slow play "Road Test Roulette", reviewing the cars of drunk people, from Series 6, Episode 9. Carr: The crowd is interviewed, and The Stig bothered. Review: Clarkson tests the Aston Martin Vanquish S in a race against Steve Coogan, driving his Ferrari F575, from Series 5, Episode 4.'),
    12: ('Polar Special', "The distance between Resolute in northern Canada and the magnetic North Pole at Ellef Ringnes Island is 450 miles. It's a journey across sea ice and unforgiving mountainous terrain where temperatures can drop to minus 65ºC - a temperature at which exposed skin can freeze in less than 30 seconds. Only fools would attempt such a journey. So Jeremy and James are attempting to do it in the now legendary Toyota Hilux and Richard hopes to make it on a sled pulled by ten Canadian Inuit dogs. Watch the complaints from environmentalists roll in."),
    22: ('Top Gear of the Pops', 'Top Gear of the Pops is a one-off musical special of the motoring show featuring Travis, Supergrass, McFly (given the task of writing a song in ten minutes) and finally Justin Hawkins - supported by Clarkson on drums, Hammond on bass and May on the keys. It was shown as part of the Comic Relief 16 March 2007 appeal, mixing elements of Top Gear with Top of the Pops, the British music chart show cancelled in 2006, and the news segment features the hosts arguing about the state of the modern music scene.  Not to be missed.'),
    28: ('Top Ground Gear Force', 'The Top Gear team of Jeremy Clarkson, James May and Richard Hammond decided, for Sport Relief, to impersonate and belittle the show Ground Force, and provide a garden makeover to the garden of one of Britain\'s sporting legends, namely Steve Redgrave. Helping them was a team of "Foreign Nationals", and on hand to provide advice on Redgrave\'s tastes was his wife, Ann Redgrave, who was erroneously addressed and referred to as "Lady Ann" rather than the proper "Lady Redgrave".'),
    41: ('Middle East Special', 'In a special extended version of the programme, Jeremy Clarkson, Richard Hammond and James May embark on an appropriately seasonal road trip as they attempt to follow the path of the Three Wise Men across the Middle East.'),
    44: ('India Special', "Jeremy Clarkson, Richard Hammond and James May set out to boost the British economy by embarking on a trade mission to India. Equipped with three old British cars and a range of uniquely British products, they set off on an epic road trip across one of the world's most fascinating and challenging countries, devotedly promoting Britain with distinctly mixed results."),
    47: ('The Perfect Road Trip', 'Seven days, more than 1,000 miles, 20 cars, two boats, a motorbike and one dream...The Perfect Road Trip. The aim: to select the ideal mode of transport for each leg of a pilgrimage from Venice, Italy to Pau in France – home to a legendary street circuit and the origins of Grand Prix racing. On the way we prepare by taking to the track at Monza – the home of Italian Formula One. We try to get noticed on the road course in Monaco in a Bugatti, a Lamborghini and a Model T Ford. After cruising the canals in Venice we take to the tarmac and things look good - thanks to the Ferrari F12 Berlinetta and Mercedes SLS Black. Throw in a Pagani Huayra, Porsche Cayman S and a GT3 as well as the Aston Martin Vanquish centenary edition, Bentley V8 convertible, Rolls Royce Phantom coupe and the face-bending BAC Mono all seems pretty perfect to us. There’s culture too. An all-out effort to get the Birmingham burger-boy to savour the culinary delights of Italy and France – including octopus and an old balcony. Then it’s time to turn up the heat even more with a Top Gear race... and the worst forfeit in television history Finally we head to the historic road course in Pau. Surely nothing could spoil our Perfect Road Trip... Enjoy...! Jeremy Clarkson & Richard Hammond.'),
    48: ('Top Gear: Uncovered', "Presented by Richard Hammond and featuring stunts and tomfoolery never before seen on TV, Top Gear Uncovered is the ultimate insight into the Top Gear world, with an exclusive look at the world of Top Gear Scientific Research, the Top Gear Diet, the Top Gear Presenter's Wardrobe and the Top Gear complaints procedure."),
    51: ('50 Years of Bond Cars', "Richard celebrates 50 years of James Bond films with a look back at the film's different vehicles, including the Aston Martin DB5 and the Lotus Esprit. He also chats to Daniel Craig and Roger Moore and goes behind the scenes on the latest Bond adventure Skyfall."),
    55: ('Top Gear Festival: Sydney', 'The Top Gear Festival special kicks off with Clarkson and May smoking V8 race utes to settle the Holden vs Ford debate, then Mark Webber turns up.'),
    68: ('Patagonia Special: Part 1', 'Jeremy, Richard and James will take a Porsche 928, Lotus Esprit and Ford Mustang through their most grueling challenge to date: a 1600-mile trek through Patagonia to the southernmost city in the world, in order to stage an epic game of car football against Argentina. There will be swamps, deserts, forests, beaches, and ski slopes for the three V8 sports cars to suffer. There will also be broken bones, mechanical calamities and even some cows. Plus, a climax that wasn’t really on the cards.'),
    69: ('Patagonia Special: Part 2', 'Jeremy, Richard and James will take a Porsche 928, Lotus Esprit and Ford Mustang through their most grueling challenge to date: a 1600-mile trek through Patagonia to the southernmost city in the world, in order to stage an epic game of car football against Argentina. There will be swamps, deserts, forests, beaches, and ski slopes for the three V8 sports cars to suffer. There will also be broken bones, mechanical calamities and even some cows. Plus, a climax that wasn’t really on the cards.'),
    70: ('An Evening with Top Gear', 'The Top Gear team preview the new series in front of a studio audience.'),
    89: ('Nepal Special', 'Top Gear sets out on a high-altitude voyage from Kathmandu, capital of Nepal, to the Forbidden City of Lo Manthang, a secretive kingdom perched high on the Tibetan plateau, on the far side of the Himalayas. It is a five-day expedition through the highest mountains, deepest gorges and harshest terrain on the planet. On their journey, the Top Gear presenters battle river crossings, mudslides and dizzying mountain passes on a trip that would test even the hardiest new 4x4s on the planet to the limit. But Paddy, Freddie and Chris aren’t crossing the Himalayas in new 4x4s. They are crossing the Himalayas in a very small old Peugeot, a very small old Renault and Nepal’s first (and only) home-built car.'),
    102: ('Driving Home for Christmas', "In this special Christmas episode, Freddie, Chris and Paddy play 'car secret Santa' for a festive road trip across Britain, transporting a giant Christmas tree as they head to Top Gear's very own winter wonderland."),
    121: ('The Big Send Off Special', ''),
    153: ('USA Road Trip', "Jeremy Clarkson, Richard Hammond and James May compare the Mercedes SLS, the Porsche 911 GT3 RS and the Ferrari 458 Italia in an epic road trip up America's east coast. Along the way they undertake a series of challenges culminating in a fight to find the fastest way into New York, all in the name of crowning the world's greatest sports car. Plus, a round up of car-related Christmas stuff and another celebrity takes to the track as the star in a Reasonably Priced Car."),
    171: ('Apocalypse', 'Just what will motoring be like in a post apocalyptic world that’s been blown to bits by nuclear bombs or a massive comet? It’s a burning question that’s on literally nobody’s mind, and we give you all the answers in this brand new, incredibly cheerful Top Gear DVD. Embarking on a terrifying journey into the future, we show you how to drive to work in the perpetual darkness of a Nuclear Winter, how to make motorsport exciting when there’s only two racing drivers left alive, and, in a world where all cars are bristling with weapons, how to survive the savage, explosive fury of a Doomsday M.O.T test. And amongst all the nuclear carnage, we also tackle the ultimate petrolhead’s dilemma – what cars would you take for a final drive if there was only one barrel of petrol left on the planet? The explosions are huge, the cars are superb, so relax and enjoy. PS. This frightening vision of a post nuclear world is backed up by top scientists, in case you think it’s us just cocking about.'),
    203: ('The Worst Car In The History Of The World', "For the first time ever, Jeremy Clarkson and James May join forces to bring you this Ultimate Top Gear Special and they are on the search for the worst car in the world... and that doesn't just mean clapped out old bangers!"),
    204: ('The Perfect Road Trip', "Seven days, more than 1,000 miles, 20 cars, two boats, a motorbike, and one dream...The Perfect Road Trip.  (Fix the original entry can't be edited)"),
    205: ('The Perfect Road Trip 2', 'In 2013 Jeremy Clarkson and Richard Hammond embarked on what they hoped would be the perfect road trip. It started well and ended, quite frankly, very badly. Unbowed, the Top Gear pair are back for another crack and this time they’re hoping to avoid inconveniences like apprehension by the French police. Welcome, then, to The Perfect Road Trip… 2. Once again, Clarkson and Hammond are seeking joy and perfection wherever it may be with a range of fast, beautiful and exciting cars unleashed on glorious roads amongst gorgeous scenery and drenched in Mediterranean sunshine. As part of their arduous research into perfection, the duo will also undertake some ridiculous challenges and hilarious stunts culminating in a strangely literal car race on the island of Capri. Top Gear – The Perfect Road Trip 2. This time it really is perfect. Except for the bits that aren’t.'),
    206: ('Top Gear At the Movies', 'Cars! Film! Cars on film! Film involving cars! You get the idea. It’s basically a Blu-ray involving those two things. Gasp as we find the perfect drift car for a gritty, Bourne Identity-style chase! Cheer as we stage a race for all those unsung heroes of the movie industry! Whoop as we find the car that makes the perfect dramatic exhaust note to dub onto an action sequence! Make some other sort of noise we haven’t thought of yet as we re-attempt the classic Man With The Golden Gun barrel roll, having frankly made a total hash of it when we first tried it on telly! All this plus a vast fleet of sexy supercars and a man with a jet pack racing a Skoda. Top Gear At The Movies. It’s better than an actual movie. Probably. Actually, it depends on which movie we’re talking about. Truth is, you’d be better judging this on a case-by-case basis. Why not write to us with the name of a film and we’ll tell you whether this Blu-ray is better or not. Actually, on second thoughts, don’t.'),
    301: ('From A-Z: Part 1', 'Alphabetical celebration of the best of the Clarkson, Hammond and May years.'),
    302: ('From A-Z: Part 2', 'Alphabetical celebration of the best of the Clarkson, Hammond and May years.'),
    312: ('Top Fails: Volume 1', 'Part one includes the team building trains out of cars which they subsequently race, attempting to outrun the Stig in a police car while driving an industrial van and destroying houses with different military equipment.'),
    313: ('Top Fails: Volume 2', "Part two includes the boys attempting to beat the train-based food delivery system in India. They later try their hand at playing with life-sized remote control cars, and James gets himself concussed in the Middle East. As if this weren't enough, we look back at the never ending attempts to destroy a Toyota Hilux that proved pointless."),
    314: ('Top Gear: The Craziest Races - Episode 2 (Italian-Style Heist)', 'Since the beginning of Top Gear, the phrase "We\'ve decided to have a race" has appeared often. Some of the races have been brief, and some have been nothing short of epic. Matt LeBlanc, one of the fastest celebrities of all time on the Top Gear test track, presents a selection of the biggest and most entertaining races of the past 13 years. Matt LeBlanc guides us through another batch of races, including an Alfa Romeo 4C versus an amphibious quad bike in the Italian lakes, a four-way race through London, and a Porsche 911 Turbo against the unstoppable force of gravity.'),
    315: ('Top Gear: The Craziest Races - Episode 6', 'Since the beginning of Top Gear, the phrase "We\'ve decided to have a race" has appeared often. Some of the races have been brief, and some have been nothing short of epic. Matt LeBlanc, one of the fastest celebrities of all time on the Top Gear test track, presents a selection of the biggest and most entertaining races from the past 13 years. In this batch of the best races from the Top Gear archives, can a Ferrari 612 beat public transport in a marathon through the French Alps? Plus, Jeremy races against the sun itself in a supercharged Jaguar, and a US military driverless vehicle goes head-to-head with the latest Range Rover.'),
    316: ('A Tribute to Sabine Schmitz', 'Freddie Flintoff, Chris Harris, Paddy McGuinness and former hosts, Jeremy Clarkson, Richard Hammond, James May, Matt LeBlanc and Rory Reid, join well-known figures from the world of motoring to share their fondest memories of their colleague Sabine, Queen of the Nurburgring.'),
    317: ('Top Gear: Ayrton Senna Tribute', 'Clarkson looks at the reasons why Ayrton Senna is considered to be - not only the best driver of his generation but the Greatest F1 Driver of all time - he won the Formula One World Drivers\' Championship in 1988, 1990 and 1991 earning him the nickname \'The King Of The Rain\'... but sadly passed on May the 1st, 1994 after crashing his car mid-race at the San Marino Grand Prix on the Autodromo Enzo e Dino Ferrari circuit located in Imola, Italy. Originally airing on the 25th of July 2010 as a segment on the main show but was sadly pulled and cut afterwards from the DVD/Blu-Ray and streaming services because of the use of unlicensed content within the segment. #RememberSenna. "Being second is to be the first of the ones who lose." - Ayrton Senna.'),
    318: ('Winter Blunderland: Part 1', "Oh, the weather outside is frightful... so get out there and start doing some stupid stuff in cars. Yes, whether it's racing a rally car against a bobsleigh, playing ice hockey with tiny Suzukis, or seeing if a Ferrari can get you from Britain to the ski slopes quicker than a plane, Top Gear has always been at the cutting edge of cold-weather, car-based messing about. Can a combine harvester be turned into a snow plough? What happens if you ski-jump a rocket-powered Mini? Does a Jaguar estate make a good ski lift? This collection sees Jeremy, James and Richard - a trio well versed in trading on thin ice - answering these vital questions, and more besides. Uniting, for the first time, some of the best Top Gear winter adventures, it's a snowy, slippery celebration of all things sub-zero. When the temperature plummets, the fun begins..."),
    319: ('Winter Blunderland: Part 2', "Oh, the weather outside is frightful... so get out there and start doing some stupid stuff in cars. Yes, whether it's racing a rally car against a bobsleigh, playing ice hockey with tiny Suzukis, or seeing if a Ferrari can get you from Britain to the ski slopes quicker than a plane, Top Gear has always been at the cutting edge of cold-weather, car-based messing about. Can a combine harvester be turned into a snow plough? What happens if you ski-jump a rocket-powered Mini? Does a Jaguar estate make a good ski lift? This collection sees Jeremy, James and Richard - a trio well versed in trading on thin ice - answering these vital questions, and more besides. Uniting, for the first time, some of the best Top Gear winter adventures, it's a snowy, slippery celebration of all things sub-zero. When the temperature plummets, the fun begins..."),
    320: ('Winter Blunderland: Part 3', "Oh, the weather outside is frightful... so get out there and start doing some stupid stuff in cars. Yes, whether it's racing a rally car against a bobsleigh, playing ice hockey with tiny Suzukis, or seeing if a Ferrari can get you from Britain to the ski slopes quicker than a plane, Top Gear has always been at the cutting edge of cold-weather, car-based messing about. Can a combine harvester be turned into a snow plough? What happens if you ski-jump a rocket-powered Mini? Does a Jaguar estate make a good ski lift? This collection sees Jeremy, James and Richard - a trio well versed in trading on thin ice - answering these vital questions, and more besides. Uniting, for the first time, some of the best Top Gear winter adventures, it's a snowy, slippery celebration of all things sub-zero. When the temperature plummets, the fun begins..."),
    321: ('Top Gear: Back in the Fast Lane', 'A special containing some of the finest and funniest moments from the the first two series, featuring a variety of the most powerful vehicles ever made. Presented by outspoken pundit Jeremy Clarkson, includes guest appearances by Harry Enfield, Jonathan Ross, Jay Kay, Steve Coogan, Anne Robinson and Tara Palmer-Tompkinson. Highlights include reviews of Aston Martin Vanquish, DB7, Pagani Zonda, Lotus Elise and Esprit plus ‘Doughnut Grannies’, ‘Plane vs. Car’ and ‘Bus Jumping Over Motorbike’.'),
    322: ('Top Gear: Revved Up', "In between mercilessly pulverising the motoring industry's slackers and bagging themselves a place in the cockpit of the latest, sleekest and fastest drives, Jeremy Clarkson, James May and Richard Hammond have had some fun racing, crashing and generally mucking about in the most unlikely vehicles. Now direct from the Top Gear bunker, Richard brings us the best, and most requested petrolhead stunts from the unmissable show's recent series."),
    323: ('Top Gear Top 41: Part 1', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    324: ('Top Gear Top 41: Part 2', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    325: ('Top Gear Top 41: Part 3', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    326: ('Top Gear Top 41: Part 4', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    327: ('Top Gear Top 41: Part 5', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    328: ('Top Gear Top 41: Part 6', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    329: ('Top Gear Top 41: Part 7', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    330: ('Top Gear Top 41: Part 8', 'Richard Hammond counts down the top forty-one, best moments from the last decade of the world’s biggest car show, ‘Top Gear,’ as chosen by the ‘Top Gear’ team. Highlights are wide and varied golden moments from the iconic series. The action packed eight-part countdown series kicks off with a supercar road trip through Romania, James May driving up an active volcano, and the identity of The Stig is finally revealed!'),
    331: ('Best Of - Episode 1', 'This week the boys head to Kazakhstan to test three very high-mileage motors, and Matt makes a special bond with an Aston Martin before getting dusty in the desert in the Ariel Nomad.'),
    332: ('Best Of - Episode 2', 'This week Chris and Matt test two all-season supercars, Chris gets sideways in an Alfa Romeo, Rory goes retro-arcade gaming in a Renault Twingo, and Matt gets to grips with a go-anywhere SUV from Russia.'),
    333: ('Best Of - Episode 3', "Chris tests two new sports cars from Japan, Matt challenges Chris to a very expensive race, Chris shows Matt the charms of the Citroen 2CV, and Rory has a special plan for the world's ugliest car."),
    334: ('Best Of - Episode 4', "This week Chris takes on Sabine in the world's toughest off-road race, and Matt puts the Dodge Demon through its paces at Nasa and then speeds up farming with an all-new tractor."),
    335: ('Best Of - Episode 5', "Matt takes Chris on a hunt for Bigfoot, Rory delves into Japan's underground car scene, Chris tears up the tarmac in the Ferrari FXX K and Matt goes on a very fast sightseeing trip around London."),
    336: ('The Best Of British', 'Jeremy, Richard and James put British cars through their paces, from the Aston Martin V8 Vantage, Noble M15 and Lotus Exige, to the Rolls Royce Phantom and the Bentley Arnage T.'),
    337: ('Best of ’14-’15: Part 1', 'Another choice compilation of horsepower, tire smoke and calamity as Jeremy Clarkson, Richard Hammond and James May engage in more high octane horseplay.'),
    338: ('Best of ’14-’15: Part 2', 'Richard Hammond marks the imminent demise of the legendary Land Rover Defender with a heart stopping attempt to drive one straight up the side of a dam.'),
    339: ('Best of ’14-’15: Part 3', 'The new series of the world’s favorite car program continues with a valuable piece of consumer research as Jeremy Clarkson, Richard Hammond and James May attempt to improve and enhance the ambulance.'),
    340: ('Best of ’14-’15: Part 4', 'James May makes a rare trip to the ‘Top Gear’ track to test the brand new 500 horsepower Mercedes-AMG GT.'),
    341: ('Best of Australia: Part 1', 'The guys challenge the hosts of the Australian version of the show to experience wildlife in cars with questionable quality.'),
    342: ('Best of Australia: Part 2', 'The hosts of the Australian version of the show offer suggestions about towing travel trailers.'),
    343: ('Best of Australia: Part 3', "The hosts of the Australian version of the show race four-wheel drive vehicles upa mountain and torture test Australia's cheapest car."),
    401: ('Series 1 Best of', 'A summary of the best clips and bits from Series 1.'),
    402: ('Series 2 Best of', 'A summary of the best clips and bits from Series 2.'),
    403: ('Series 3 Best of', 'Highlights from Season 3.'),
    404: ('Series 4 Best of', 'Highlights from Season 4.'),
    405: ('Series 5 Best of', 'Highlights from Season 5.'),
    406: ('Series 7 Best of', 'clips from the best moments of season 7.'),
    407: ('Series 8 Best of: Part 1', 'Highlights from Season 8.'),
    408: ('Series 8 Best of: Part 2', 'Highlights from Season 8.'),
    409: ('Series 8 Best of: Part 3', 'Highlights from Season 8.'),
    410: ('Series 9 Best of', 'Summary of the best clips from Season 9.'),
    411: ('Series 10 Best of: Part 1', 'The team take a look back at highlights of the motoring series, including the fastest new models, the most desirable classics and the craziest stunts. Plus, the best - and worst - of Star in a Reasonably Priced Car.'),
    412: ('Series 10 Best of: Part 2', 'The team take a look back at highlights of the motoring series, including the fastest new models, the most desirable classics and the craziest stunts. Plus, the best - and worst - of Star in a Reasonably Priced Car.'),
    413: ('Series 10 Best of: Part 3', 'The team take a look back at highlights of the motoring series, including the fastest new models, the most desirable classics and the craziest stunts. Plus, the best - and worst - of Star in a Reasonably Priced Car.'),
    414: ('Series 10 Best of: Part 4', "A selection of highlights from the 2007 series, including an experiment conducted to determine the fastest way of travelling across London during peak time. James May decides whether the Rolls Royce Phantom Drophead Coupe deserves the title of the world's most luxurious car, while Jeremy Clarkson puts the speedy Ascari A10 through its paces. With Simon Cowell and Lawrence Dallaglio featuring in Star in a Reasonably Priced Car."),
    415: ('Series 11 Best of', 'Highlights from Season 11.'),
    416: ('Series 12 Best of: Part 1', "Richard Hammond and James May travel to the Riviera to race a classic Ferrari Daytona against a state of the art powerboat. Meanwhile, Jeremy Clarkson conducts a 'serious' road test of the new Ford Fiesta - with a little help from the Royal Marines."),
    417: ('Series 12 Best of: Part 2', 'A special featuring a selection of highlights from Top Gear in 2008. Jeremy, James and Richard fall in love with three old Alfa Romeos when they take them on a road trip across England. Also in the show, Richard discovers the possible future of personal transport in Japan whilst James May conducts a power test of the new Zonda F convertible hypercar. The star in the reasonably priced car is Will Young.'),
    418: ('Series 12 Best of: Part 3', 'Jeremy Clarkson, James May and Richard Hammond travel to Japan for an epic race between the Nissan GTR and the Bullet Train. Also in the show, Jeremy takes the awesome Mercedes CLK Black for a test drive in Wales and James heads to California where he discovers that Honda have saved the world. The star in the reasonably priced car is Jay Kay.'),
    419: ('Series 12 Best of: Part 4', "Motoring news and views from the usual team. Jeremy, James and Richard travel to Belgium to do battle with the German presenters of D Motor - Top Gear's German equivalent. Also in the show, Richard travels to the Alps where he races his Audi RS6 against two extreme speed skiers, and Jeremy travels to the countryside to go foxhunting in a Daihatsu Terios. The star in a reasonably priced car is the Mayor of London, Boris Johnson."),
    420: ('Series 13 and 14 Best of: Part 1', 'Jeremy Clarkson, Richard Hammond and James May star in a compilation of their finest moments from 2009 featuring amazing challenges, spectacular stunts and a small amount of bickering. Plus The Stig attacks the track in a new sports car and there is another chance to see a classic celebrity guest in the Reasonably Priced Car.'),
    421: ('Series 13 and 14 Best of: Part 2', ''),
    422: ('Series 13 and 14 Best of: Part 3', ''),
    423: ('Series 13 and 14 Best of: Part 4', ''),
    424: ('Best of Season 15: Part 1', ''),
    425: ('Best of Season 15: Part 2', ''),
    426: ('Best of Season 16: Part 1', 'Highlights of season 16, including a test drive in Albania with a mafia theme, Clarkson test drives the Skoda Yeti and compares it in a number of unusual challenges and John Bishop is the Star in a Reasonably Car.'),
    427: ('Best of Season 16: Part 2', 'Highlights of season 16, including Top Gears attempt at dealing with snow on the roads by converting a combine harvester, Clarkson test drives the Zonda R and Jonathan Ross is the the Star in a Reasonably Car.'),
    428: ('Best of Season 17 and 18: Part 1', 'A compilation of amazing challenges, spectacular stunts and a small amount of bickering.'),
    429: ('Best of Season 17 and 18: Part 2', 'A compilation of amazing challenges, spectacular stunts and a small amount of bickering.'),
    430: ('Best of Season 17 and 18: Part 3', 'A compilation of amazing challenges, spectacular stunts and a small amount of bickering.'),
    431: ('Best of Season 17 and 18: Part 4', 'A compilation of amazing challenges, spectacular stunts and a small amount of bickering.'),
    432: ('Best of Season 19: Part 1', 'Jeremy Clarkson, Richard Hammond and James May star in a compilation of their finest moments from Series 19 featuring amazing challenges, spectacular stunts and a small amount of bickering. Plus another chance to see a classic celebrity guest in the Reasonably Priced Car.'),
    433: ('Best of Season 19: Part 2', 'Jeremy Clarkson, Richard Hammond and James May star in a compilation of their finest moments from Series 19, featuring amazing challenges, spectacular stunts and a small amount of bickering. Plus another chance to see a classic celebrity guest in the Reasonably Priced Car.'),
    434: ('Best of Season 20 and Season 21: Part 1', 'Another choice compilation of horsepower, tyre smoke and calamity as Jeremy Clarkson, Richard Hammond and James May engage in more high-octane horseplay.'),
    435: ('Best of Season 20 and Season 21: Part 2', 'Another choice compilation of horsepower, tyre smoke and calamity as Jeremy Clarkson, Richard Hammond and James May engage in more high-octane horseplay.'),
    436: ('Best of Season 20 and Season 21: Part 3', 'Another choice compilation of horsepower, tyre smoke and calamity as Jeremy Clarkson, Richard Hammond and James May engage in more high-octane horseplay.'),
    437: ('Best of Season 20 and Season 21: Part 4', 'Another choice compilation of horsepower, tyre smoke and calamity as Jeremy Clarkson, Richard Hammond and James May engage in more high-octane horseplay.'),
    438: ('Best of Top Gear Series 29 & 30: Part 1', 'Another chance to see some highlights of the recent series featuring Chris Harris, Freddie Flintoff and Paddy McGuinness messing around in cars. Freddie attempts to drive 200mph in a Jaguar XJ220, the team try out some of James Bond’s greatest cars, and the Lamborghini Sian gets a test drive.'),
}

# Single episodes on the whiplash.cc channels whose source S/E is wrong (title, sub-title):
# (season, episode, description) - Taqi's numbers and text.
WL_EPISODE_PINS = {
    ("Dad's Army", "The Love of Three Oranges"): (8, 8,
        "The platoon decide to help the vicar with his bazaar to raise money for comforts for the troops. "
        "Three oranges are to be auctioned, and Captain Mainwaring is determined to get one for his wife."),
    ("King of the Hill", "The Honeymooners"): (13, 21,
        "Hank is shocked when his mother announces she is marrying a man she has only known for a few weeks. "
        "Soon after, the newlyweds celebrate by purchasing an RV and heading to Hank's."),
}

# Episode titles for whiplash.cc shows whose feed only says "Episode N": from Taqi's IMDb pages, normalized
# (house capitals, " / " between segments, ": Part N", no trailing ":"). whiplash_guide.json =
# {show: {"S.E": [title, IMDb plot]}}; only episodes IMDb has a real title AND a plot for are in it.
WL_GUIDE_FILE = "whiplash_guide.json"
try:
    with open(WL_GUIDE_FILE, encoding="utf-8") as _f:
        WL_GUIDE = json.load(_f)
except Exception as _e:
    print(f"  {WL_GUIDE_FILE} not loaded ({_e}) - those sub-titles stay as the feed has them")
    WL_GUIDE = {}
_WL_GUIDE_STOP = {"The", "And", "This", "That", "With", "For", "From", "Plus", "Meanwhile", "Elsewhere", "Also",
                  "Top", "Gear", "Jeremy", "Clarkson", "Richard", "Hammond", "James", "May", "Star", "Reasonably",
                  "Priced", "Car", "Episode", "They", "Their", "Its", "Into", "When", "While", "After", "Four",
                  "Contains"}

def _wl_guide_words(text):
    return {w for w in re.findall(r"\b[A-Z][A-Za-z0-9'-]{2,}|\b\d{2,}\b", text or "") if w not in _WL_GUIDE_STOP}

# Shows whose feed S/E always matches IMDb's: the IMDb title is used without the description check,
# and a named sub-title is standardized to it when they share a word ("Pastry" -> "Pastry Week").
WL_GUIDE_TRUST = {"The Great British Bake Off"}

def _wl_guide(prog, title, s_el):
    """Placeholder "Episode N" sub-title -> the IMDb title, but only if the feed's own (TMDB) description
    and the IMDb plot name at least two of the same things (cars, places, guests); otherwise logged and left.
    No IMDb title/plot for the episode -> the placeholder goes."""
    eps = WL_GUIDE.get(title)
    placeholder = s_el is None or not s_el.text or re.fullmatch(r"\s*Episode\s*\d+\s*", s_el.text)
    if not eps or (not placeholder and title not in WL_GUIDE_TRUST):
        return
    on = next((en.text for en in prog.findall("episode-num") if en.get("system") == "onscreen"), "") or ""
    m = re.match(r"^S(\d+) E(\d+)", on.strip())
    if not m:
        return
    entry = eps.get(f"{int(m.group(1))}.{int(m.group(2))}")
    if not entry:
        if s_el is not None:
            prog.remove(s_el)                          # nothing on IMDb: no placeholder sub-title
        return
    if title in WL_GUIDE_TRUST:
        if not placeholder:
            words = lambda x: set(re.findall(r"[a-z]{4,}", x.lower())) - {"week", "final", "semi", "quarter", "great"}
            if not (words(s_el.text) & words(entry[0])):
                if s_el.text.strip() != entry[0]:
                    print(f"  NOTE: {title} {on}: feed sub-title {s_el.text!r} kept, IMDb says {entry[0]!r}")
                return
        if s_el is None:
            s_el = ET.Element("sub-title", {"lang": "en"})
            prog.insert(1, s_el)
        s_el.text = entry[0]
        return
    desc = prog.findtext("desc") or ""
    if desc and len(_wl_guide_words(desc) & _wl_guide_words(entry[1])) < 2:
        print(f"  WARNING: IMDb title not added, description doesn't match: {title} {on} -> {entry[0]!r}")
        return
    if s_el is None:
        s_el = ET.Element("sub-title", {"lang": "en"})
        prog.insert(1, s_el)
    s_el.text = entry[0]

def _wl_pin(prog):
    """whiplash.cc channels: pinned single episodes, and Top Gear specials (S00, TMDB names/text)."""
    title = (prog.findtext("title") or "").strip()
    s_el = prog.find("sub-title")
    sub = (s_el.text or "").strip() if s_el is not None else ""
    pin = WL_EPISODE_PINS.get((title, sub))
    if pin:
        _wl_set_se(prog, pin[0], pin[1]); _set_desc(prog, pin[2])
        return True
    if title in WL_GUIDE:
        _wl_guide(prog, title, s_el)
        s_el = prog.find("sub-title")
        sub = (s_el.text or "").strip() if s_el is not None else ""
    if title == "Top Gear" and sub:
        norm = lambda x: re.sub(r"[^a-z0-9]+", " ", x.lower().replace(": part ", " ")).strip()
        names = {norm(t): n for n, (t, _) in TOPGEAR_SPECIALS.items()}
        n = names.get(norm(sub)) or names.get(norm(re.sub(r"\s*\((\d)\)$", r" \1", sub)))
        if n:
            nm, desc = TOPGEAR_SPECIALS[n]
            s_el.text = nm
            _wl_set_se(prog, 0, n)
            if desc:
                _set_desc(prog, desc)
            return True
    return False

def _transformers_pin(prog):
    """Window TV: every "The Transformers (1984)" slot takes its name, S/E and text from the IMDb
    list above - matched by the feed's episode name (typos and an "E63 " prefix allowed), else by
    the feed's own S/E when it is a real one."""
    t = prog.find("title")
    if t is None or (t.text or "").strip() != "The Transformers (1984)":
        return False
    s_el = prog.find("sub-title")
    name = _WL_ABS_PREFIX.sub("", (s_el.text or "") if s_el is not None else "").strip()
    se = None
    if name:
        norm = lambda x: re.sub(r"^the ", "", _norm(x))
        names = {norm(v[0]): k for k, v in TRANSFORMERS_1984.items()}
        hit = names.get(norm(name)) or names.get(next(iter(difflib.get_close_matches(
            norm(name), list(names), n=1, cutoff=0.85)), ""))
        se = hit
    if not se:
        ns = next((e.text for e in prog.findall("episode-num") if e.get("system") == "xmltv_ns"), "") or ""
        mm = re.match(r"\s*(\d+)\s*\.\s*(\d+)", ns)
        if mm and (int(mm.group(1)) + 1, int(mm.group(2)) + 1) in TRANSFORMERS_1984:
            se = (int(mm.group(1)) + 1, int(mm.group(2)) + 1)
    if not se:
        return False
    nm, desc = TRANSFORMERS_1984[se]
    if s_el is None:
        s_el = ET.Element("sub-title", {"lang": "en"}); prog.insert(list(prog).index(t) + 1, s_el)
    s_el.text = nm
    _wl_set_se(prog, se[0], se[1])
    _set_desc(prog, desc)
    return True

_YEAR_IN_TITLE = re.compile(r"\(\s*(?:19|20)\d\d\s*\)|\[\s*(?:19|20)\d\d\s*\]")

def _one_year(title):
    """House rule, enforced on EVERY title before writing: at most one release year.
    Keeps the first "(YYYY)" and drops any later one, wherever they sit
    ("Film (1997) (1997)", "Film (1995) [Dub] (1995)", "Film [1997] (1997)")."""
    if not title:
        return title
    title = re.sub(r"\b((?:19|20)\d\d)\s*\(\s*\1\s*\)", r"(\1)", title)   # "Film 1997 (1997)"
    hits = list(_YEAR_IN_TITLE.finditer(title))
    if len(hits) < 2:
        return title
    out = title[:hits[0].end()]
    for prev, h in zip(hits, hits[1:]):
        out += title[prev.end():h.start()].rstrip() if title[prev.end():h.start()].strip() else ""
    out += title[hits[-1].end():]
    return re.sub(r"\s{2,}", " ", out).strip()

def _cinema_tidy(progs, cache):
    """Whiplash Cinema: the ~3-min "WhiplashCinemaTree" intro is folded into the film after it
    (the film's slot starts at the intro), and films get their release year in the title."""
    by_start = {p.get("start"): p for p in progs}
    out = []
    for p in progs:
        if re.fullmatch(r"(?i)whiplash\s*cinema\s*tree", (p.findtext("title") or "").strip()):
            nxt = by_start.get(p.get("stop"))
            if nxt is not None:
                nxt.set("start", p.get("start"))
                continue
        out.append(p)
    for p in out:
        t = p.find("title")
        name = (t.text or "").strip() if t is not None else ""
        if (not name or "off-air" in name.lower() or "suspended" in name.lower()
                or p.find("episode-num") is not None or _YEAR_IN_TITLE.search(name)):
            continue
        try:
            year = _movie_meta(name, cache)[0] if cache is not None else None
        except Exception:
            year = None
        if year:
            t.text = f"{name} ({year})"
    return out

def copy_whiplash(tv, root, cache=None):
    resolve = _wl_resolve(root)
    for src_id, (local_id, _) in WL_CHANNEL_MAP.items():
        progs = []
        for prog in root.findall("programme"):
            if resolve.get(prog.get("channel")) != src_id: continue
            np = ET.fromstring(ET.tostring(prog)); np.set("channel", local_id)
            _strip_local_images(np); _space_onscreen(np); _add_fixed_desc(np); _wl_rename(np)
            try:
                _wl_pin(np) or _transformers_pin(np) or _wl_fill_gaps(np, cache)
            except Exception as e:                       # a lookup hiccup must never drop the channel
                print(f"  WHIPLASH gap-fill skipped ({local_id}): {e}")
            progs.append(np)
        n0 = len(progs)
        if local_id == "whiplashcinema":
            progs = _cinema_tidy(progs, cache)
        progs = _merge_fillers(local_id, progs)
        for np in progs: tv.append(np)
        if progs:
            extra = f" (fillers merged from {n0})" if len(progs) != n0 else ""
            print(f"  {local_id}: {len(progs)} programmes{extra}")

def _guide_get(gdef, name):
    """Look a feed episode name up in a name-mode guide. A sub-title that packs several
    segments ("A Great Day; Follow Me") is split on ';' and each part looked up; the
    result joins titles and descriptions with " / " and takes the first segment's S/E."""
    eps = gdef["eps"]
    hit = eps.get(_guide_norm(name))
    if hit or ";" not in name:
        return hit
    parts = [x.strip() for x in name.split(";") if x.strip()]
    found = [eps.get(_guide_norm(x)) for x in parts]
    if not all(found):
        return None
    out = {"title": " / ".join(f.get("title") or x for f, x in zip(found, parts)),
           "desc": " / ".join(f["desc"] for f in found if f.get("desc")) or None}
    if found[0].get("se"):
        out["se"] = found[0]["se"]
        out["se_all"] = [f.get("se") for f in found]   # every segment's S/E -> "E14+E16"
    return out

def build_eel(tv, root, cache):
    got_desc = got_sub = 0
    # Resolve each configured Eel channel to the source id present in THIS feed.
    # Prefer the configured id; if it has vanished (feed renumbered it), auto-switch
    # to whichever DECLARED channel now carries the matching display-name, keyed on
    # the stable tvg-id. Undeclared "orphan" programme ids are ignored.
    declared = {c.get("id"): (c.findtext("display-name") or "") for c in root.findall("channel")}
    # ids that actually carry programmes. The feed's channel declarations flip between
    # renumbered ids (Nov 27 2026: it declared the stale C121.244 "E Toons" while the live
    # eToons grid sat under the UNdeclared C122.245), so a configured id counts as present
    # if it has programmes, declared or not.
    with_progs = {p.get("channel") for p in root.findall("programme")}
    name2local = {_norm_chan_name(disp): loc for loc, disp in EEL_CHANNEL_MAP.values()}
    for _alias, _loc in EEL_NAME_ALIASES.items():
        name2local[_norm_chan_name(_alias)] = _loc
    resolved = {}   # src_id_in_feed -> (local_id, display)
    # Content check for Toon Diggity: the feed keeps a stale twin (Nov 27 2026: declared
    # C121.244 = old Cartoon Shuffle grid, undeclared C122.245 = live eToons grid). Whichever
    # configured id carries the eToons segment titles wins, whatever the declarations say.
    _seg = {"Terry Toons", "Columbia Cavalcade", "Universal Union", "Paramount Potluck", "MGM Gems"}
    _td_ids = [cid for cid, (loc, _) in EEL_CHANNEL_MAP.items() if loc == "toon-diggity"]
    _td_live = [cid for cid in _td_ids if any((p.findtext("title") or "").strip() in _seg
                for p in root.findall("programme") if p.get("channel") == cid)]
    if len(_td_live) > 1:                # both carry it (Nov 27 2026 "ID fixed"): trust the declared one
        _decl = [cid for cid in _td_live if cid in declared]
        _td_live = _decl or _td_live[-1:]
    if len(_td_live) == 1:
        resolved[_td_live[0]] = EEL_CHANNEL_MAP[_td_live[0]]
    # newest ids are listed last, so walk the map backwards: if the feed still declares an
    # old id next to the new one, the newest wins and the channel is never doubled
    for want_id, (local_id, display) in reversed(list(EEL_CHANNEL_MAP.items())):
        if local_id in {loc for loc, _ in resolved.values()}:
            continue
        if want_id in declared or want_id in with_progs:
            resolved[want_id] = (local_id, display)
            if want_id not in declared:
                print(f"  NOTE: Eel '{display}' using {want_id} (has programmes but the feed "
                      f"doesn't declare it)")
            continue
        alt = next((cid for cid, cname in declared.items()
                    if cid not in EEL_CHANNEL_MAP and name2local.get(_norm_chan_name(cname)) == local_id), None)
        if alt:
            resolved[alt] = (local_id, display)
            print(f"  NOTE: Eel '{display}' source id changed {want_id} -> {alt} "
                  f"(auto-matched by display-name; update EEL_CHANNEL_MAP to silence)")
        # (no match by id or name: handled by the last-resort pass below)
    # Last resort for a rebrand we have no alias for yet: if a channel is still unresolved and
    # exactly ONE declared feed channel is unclaimed, that must be it (the feed carries only
    # Eel / Fizz / Toon Diggity). Logged loudly so the alias can be added.
    got_local = {loc for loc, _ in resolved.values()}
    for want_id, (local_id, display) in EEL_CHANNEL_MAP.items():
        if local_id in got_local:
            continue
        got_local.add(local_id)          # one decision (and one log line) per channel
        free = [cid for cid in declared if cid not in resolved and cid not in EEL_CHANNEL_MAP]
        if len(free) == 1:
            resolved[free[0]] = (local_id, display); got_local.add(local_id)
            print(f"  NOTE: Eel '{display}' not found by id or name; using the only unclaimed feed "
                  f"channel {free[0]} ('{declared[free[0]]}'). Add its name to EEL_NAME_ALIASES.")
        else:
            print(f"  WARNING: Eel '{display}' not found by id or name ({len(free)} unclaimed feed "
                  f"channels) -> this channel will be EMPTY this run")
    _order = {loc: i for i, (loc, _) in enumerate(EEL_CHANNEL_MAP.values())}
    resolved = dict(sorted(resolved.items(), key=lambda kv: _order.get(kv[1][0], 99)))   # Eel, Fizz, Toon Diggity
    for src_id, (local_id, _) in resolved.items():
        n = 0
        for prog in root.findall("programme"):
            if prog.get("channel") != src_id: continue
            raw_title = (prog.findtext("title") or "").strip()
            title, sub, season, ep, ep_end = parse_title(raw_title)
            if sub: sub = _clean(sub) or None                                 # "– Misfit Love" -> "Misfit Love"
            title = _rename(_decap(title))                                    # BLOCK CAPS -> Title Case
            if season is not None and season in SEASON_REMAP.get(title, {}):
                season = SEASON_REMAP[title][season]                          # T225 Tenchi Universe -> S01 E25
            if title == "Batman: The Animated Series" and season == 2 and ep and 21 <= ep <= 20 + len(TNBA_PRODUCTION):
                # Fizz's library files The New Batman Adventures under BTAS S2 after its 20 episodes,
                # in production order (feed S2 EP37 = "Old Wounds", EP38 = "The Demon Within");
                # shown with IMDb's airing S/E (Demon Within = S01 E10)
                tnba_n = ep - 20                         # own name: "n" is build_eel's programme counter
                title = "The New Batman Adventures"
                season, ep = TNBA_BY_NAME[TNBA_PRODUCTION[tnba_n - 1]]
            if title == "Digimon" and season in DIGIMON_SERIES:        # "Digimon 2x03" -> Adventure 02 S01 E03
                title, season = DIGIMON_SERIES[season], 1
                if title in SPLIT_BY_TMDB_SEASONS and ep:
                    season, ep = _split_by_tmdb_seasons(title, ep, cache)
            _jm = re.match(r"^(Dragon Ball(?: Z)?)\s+(\d{1,3})\s*[-+&/]\s*(\d{1,3})$", raw_title.strip(), re.I)
            if _jm:                              # joint slot "Dragon Ball Z 140-141" (absolute numbers)
                title, sub, season = _jm.group(1).title().replace("Z", "Z"), None, 1
                ep, ep_end = int(_jm.group(2)), int(_jm.group(3))
            pinned = False                       # title/sub/S-E/desc fully set from a built-in list
            _jse = None                          # joint-slot S/E list from a built-in list
            if title == "Tenchi Universe" and ep and 1 <= ep <= len(TENCHI_UNIVERSE):
                _arc, season, ep, sub, _syn = TENCHI_UNIVERSE[ep - 1]
                title, ep_end, pinned = f"Tenchi Universe - {_arc}", None, True
            elif title == "Dragon Ball Z" and ep and season in (None, 1) and 1 <= ep <= len(DRAGON_BALL_Z):
                # absolute 1-291 -> TMDB saga S/E; a joint slot ("140-141") joins names/synopses with " / "
                _es = [DRAGON_BALL_Z[i - 1] for i in range(ep, (ep_end or ep) + 1) if i <= len(DRAGON_BALL_Z)]
                title = f"Dragon Ball Z - {_es[0][2]}"
                season, ep = _es[0][0], _es[0][1]
                sub = " / ".join(e[3] for e in _es); _syn = " / ".join(e[4] for e in _es)
                ep_end, _jse = _joint_nums([(e[0], e[1]) for e in _es])
                pinned = True
            elif title == "Dragon Ball" and ep and season in (None, 1) and 1 <= ep <= len(DRAGON_BALL):
                _es = [(1, i) + DRAGON_BALL[i - 1] for i in range(ep, (ep_end or ep) + 1) if i <= len(DRAGON_BALL)]
                title = f"Dragon Ball (1986) - {_es[0][2]}"     # the 1986 series, absolute 1-153, one season
                season, ep = 1, _es[0][1]
                sub = " / ".join(e[3] for e in _es); _syn = " / ".join(e[4] for e in _es)
                ep_end, _jse = _joint_nums([(e[0], e[1]) for e in _es])
                pinned = True
            elif title == "Nightmare Ned" and not ep and sub and _nn_story(sub):
                season, ep = 1, _nn_story(sub)                # feed gave only a story name: its story number
                sub, _syn = NIGHTMARE_NED[ep]                 # is the half-hour it plays (feed E04 = #4)
                ep_end, pinned = None, True
            elif title == "Nightmare Ned" and ep and (ep - NN_OFFSET) in NIGHTMARE_NED:
                season, ep = 1, ep - NN_OFFSET
                sub, _syn = NIGHTMARE_NED[ep]
                ep_end, pinned = None, True
            elif re.match(r"^(?:Aeon|Æon) Flux$", title) and (sub or ep):
                i = _AEON_BY_NAME.get(re.sub(r"[^a-z]", "", (sub or "").lower()))
                if i is None and ep:                               # no name match: running number
                    i = ep - 1 if (season or 1) == 1 else next((k for k, r in enumerate(AEON_FLUX)
                                                                 if r[:2] == (season, ep)), None)
                if i is not None and 0 <= i < len(AEON_FLUX):
                    season, ep, sub, _syn = AEON_FLUX[i]
                    ep_end, pinned = None, True
            elif re.match(r"^Totally Spies!?(?: \(2001\))?$", title) and ep and (season or 1, ep) in TOTALLY_SPIES:
                season = season or 1
                sub, _syn = TOTALLY_SPIES[(season, ep)]          # IMDb (air order); TMDB names/texts are off
                ep_end, pinned = None, True
            elif title == "Teen Titans" and re.search(r"(?i)\blost episode\b", (sub or "") + " " + raw_title):
                sub, _syn = TEEN_TITANS[(0, 0)]               # the Lost Episode -> S00 E00
                season, ep, ep_end, pinned = 0, 0, None, True
            elif title == "Teen Titans" and ep and (season or 1, ep) in TEEN_TITANS:
                season = season or 1
                sub, _syn = TEEN_TITANS[(season, ep)]
                ep_end, pinned = None, True
            elif _MILK_CHAN_RE.match(title.strip()) and ep:
                try:                                      # slot length picks the series (see MILK_CHAN_1998)
                    _mins = (_wl_t(prog.get("stop") or "") - _wl_t(prog.get("start") or "")).total_seconds() / 60
                except ValueError:
                    _mins = 25
                _mc = (("OH! Super Milk Chan", OH_MILK_CHAN) if _mins >= 15
                       else ("Super Milk Chan", MILK_CHAN_1998))
                if 1 <= ep <= len(_mc[1]):
                    title = _mc[0]
                    sub, _syn = _mc[1][ep - 1]
                    season, ep_end, pinned = 1, None, True
            elif title == "Gunsmith Cats" and ep and 1 <= ep <= len(GUNSMITH_CATS):
                sub, _syn = GUNSMITH_CATS[ep - 1]
                season, ep_end, pinned = 1, None, True
            elif title == "DuckTales (1987)" and ep and (season or 1, ep) in DUCKTALES:
                season = season or 1                     # feed S/E == IMDb S/E (TMDB's names run off)
                sub, _syn = DUCKTALES[(season, ep)]
                ep_end, pinned = None, True
            elif title == "The Charlie Brown and Snoopy Show" and ep and (season or 1, ep) in CHARLIE_BROWN_SNOOPY:
                season = season or 1                     # feed S/E == IMDb S/E
                sub, _syn = CHARLIE_BROWN_SNOOPY[(season, ep)]
                ep_end, pinned = None, True
            elif title == "Beyblade" and ep and (season or 1, ep) in BEYBLADE:
                season = season or 1                     # the 2001 original (Tyson/Dragoon), TMDB per season
                sub, _syn = BEYBLADE[(season, ep)]
                ep_end, pinned = None, True
            elif title == "The New Batman Adventures" and ep and (season or 1, ep) in TNBA:
                season = season or 1                     # IMDb names + synopses (see the BTAS S2 remap above)
                sub, _syn = TNBA[(season, ep)]
                ep_end, pinned = None, True
            elif raw_title.lower().startswith("the clash - live in tokyo"):
                title = "The Clash: Live in Tokyo (1982)"          # TMDB title; feed puts "Live in Tokyo" in the sub-title
                sub, season, ep, ep_end, pinned = None, None, None, None, True
                _syn = FIXED_DESC["The Clash: Live in Tokyo (1982)"]
            elif raw_title.lower().startswith("minor threat") and re.search(r"9:?30", raw_title):
                title = "Minor Threat: Live at the 9:30 Club (1983)"   # feed: "Minor Threat - Live at 930 Club (1983)"
                sub, season, ep, ep_end, pinned = None, None, None, None, True
                _syn = FIXED_DESC["Minor Threat: Live at the 9:30 Club (1983)"]
            elif raw_title.lower().startswith("black flag") and "stone" in raw_title.lower():
                title = "Black Flag: Live at The Stone (1984)"     # feed splits it into title + "Live at The Stone (1984)"
                sub, season, ep, ep_end, pinned = None, None, None, None, True
                _syn = FIXED_DESC["Black Flag: Live at The Stone (1984)"]
            elif title == "World Shut Your Mouth":           # no episode names or synopses anywhere: show blurb, S/E kept
                sub, ep_end, pinned = None, None, True
                season = season or 1
                _syn = FIXED_DESC["World Shut Your Mouth"]
            elif title == "Lupin III" and sub and "mamo" in sub.lower():   # feed: "Lupin III" + "The Mystery Of Mamo (1978)"
                title = "Lupin III: The Mystery of Mamo (1978)"          # a film: official title, no sub-title / S/E
                sub, season, ep, ep_end, pinned = None, None, None, None, True
                _syn = FIXED_DESC[title]
            elif title == "Lupin III" and sub and re.search(r"\((?:19|20)\d\d\)\s*$", sub):
                # any other Lupin film: "Lupin III" + "The Castle of Cagliostro (1979)"
                title = f"Lupin III: {sub.strip()}"                       # official title, no sub-title / S/E
                sub, season, ep, ep_end, pinned = None, None, None, None, True
                _syn = FIXED_DESC.get(title)
                if not _syn:
                    try:                                                  # TMDB files the films as "Lupin the Third: ..."
                        _syn = _movie_meta(title.replace("Lupin III:", "Lupin the Third:"), cache)[1]
                        if not _syn and OMDB_KEY:
                            _syn = _omdb_plot(re.sub(r"\s*\(\d{4}\)$", "", title), cache, "movie")
                    except Exception:
                        _syn = None
                    _syn = _syn or None
            elif (title, season, ep) in EPISODE_PINS:        # single episodes the lookups come back empty for
                sub, _syn = EPISODE_PINS[(title, season, ep)]
                ep_end, pinned = None, True
            elif re.match(r"^billy (?:&|and) mandy save christmas(?: \(2005\))?$", raw_title.strip(), re.I):
                title, sub = "The Grim Adventures of Billy & Mandy", "Billy & Mandy Save Christmas"
                season, ep, ep_end, pinned = 4, 14, None, True
                _syn = BILLY_MANDY_XMAS
            elif re.match(r"^kenny vs\.? spenny:? pilot$", raw_title.strip(), re.I):
                title, sub = "Kenny vs. Spenny", "Who Can Gain the Most Weight?"
                season, ep, ep_end, pinned = 1, 0, None, True
                _syn = ("Kenny swaps Spenny's protein powder for weight-loss powder, causing Spenny to lose "
                        "weight. Kenny also crushes up laxatives and mixes them into the weight-loss "
                        "milkshake powder.")
            elif _TOM_GREEN_RE.match(title.strip()):
                title = "The Tom Green Show (1999)"      # Moviefone S1-S3; show synopsis where it has no text
                if ep and (season or 1, ep) in TOM_GREEN:
                    season = season or 1
                    sub, _syn = TOM_GREEN[(season, ep)]
                    ep_end = None
                _syn = _syn if (ep and (season or 1, ep) in TOM_GREEN and _syn) else TOM_GREEN_SHOW
                pinned = True
            elif title == "The Sifl & Olly Show" and ep and (season or 1, ep) in SIFL_OLLY:
                season = season or 1                     # TheTVDB S1-S2, TMDB S3, IMDb S4
                sub, _syn = SIFL_OLLY[(season, ep)]
                _syn = _syn or SIFL_OLLY_SHOW
                if season == 3:
                    title = "The Sifl & Olly Show - Lost Episodes"   # arc, as Tenchi Universe / Dragon Ball Z
                ep_end, pinned = None, True
            elif title == "The Ping Pong Club" and ep and (season or 1, ep) in PING_PONG_CLUB:
                season = season or 1                     # TMDB names; show synopsis where TMDB has no episode text
                sub, _syn = PING_PONG_CLUB[(season, ep)]
                _syn = _syn or PING_PONG_CLUB_SHOW
                ep_end, pinned = None, True
            elif title == "Radio Free Roscoe" and ep and season in (1, 2) and (26 * (season - 1) + ep) in RADIO_FREE_ROSCOE:
                sub, _syn = RADIO_FREE_ROSCOE[26 * (season - 1) + ep]   # Wikipedia, Canadian 2 x 26 order
                ep_end, pinned = None, True
            elif title == "Starcade":                     # fixed desc, no sub-title; S/E kept (TMDB: one season, 134 eps)
                sub, ep_end, _syn, pinned = None, None, FIXED_DESC["Starcade"], True
                _m = re.search(r"(\d{1,3})\s*$", raw_title)   # "Eps116" = absolute 116, not S01 E16
                ep = int(_m.group(1)) if _m else ep
                season = 1 if ep else None
            elif title == "Storm Hawks" and ep:
                _abs = ep if season in (None, 1) else 26 * (season - 1) + ep   # feed sends absolute "47"
                if 1 <= _abs <= len(STORM_HAWKS):
                    season, ep, sub, _syn = STORM_HAWKS[_abs - 1]
                    ep_end = None
                    pinned = _syn is not None   # no episode text -> normal lookups fill it (S/E now right)
            elif title == "1000 Ways to Die" and sub:
                _w = WAYS_TO_DIE_1000.get(_guide_norm(sub))
                if _w:
                    sub, _syn = _w
                    pinned = True                        # S/E stays the feed's
            title = _eel_segment_rename(title, prog.get("start"), local_id)   # time/channel-based renames
            if season is None:                    # "This Is America, Charlie Brown: Part 2" -> S01 E02
                pm = _PART_TAIL.match(f"{title}: {sub}" if sub else title)
                if pm and pm.group(1) in PART_AS_EPISODE:
                    title, sub = pm.group(1), None
                    season, ep = 1, int(pm.group(2) or pm.group(3) or pm.group(4))
            if sub and season is None:            # "Show" + "Special" split by the feed -> one known title
                _j = f"{title}: {sub}"
                _r = _rename(_j)
                if _r != _j or _r in FIXED_DESC:
                    title, sub = _r, None
            fm = _FILM_FRANCHISE.match(title)
            if fm and sub:
                yr = re.search(r"\((?:19|20)\d\d\)", sub) or re.search(r"\((?:19|20)\d\d\)", raw_title)
                if yr:
                    film = re.sub(r"\s*\((?:19|20)\d\d\)\s*", " ", sub).strip()
                    # joint parts in one slot: "(1-2)", "(1 & 2)", "Parts 1 and 2", "Part 1 / Part 2"
                    _pj = re.search(r"(?:\bparts?\s*|\()(\d)\s*(?:-|&|\+|and|/\s*part)\s*(\d)\)?\s*$", film, re.I)
                    _pt = None if _pj else re.search(r"(?:\bpart\s*|\()(\d)\)?\s*$", film, re.I)   # "(2)" / "Part 2"
                    if _pj or _pt: film = film[:(_pj or _pt).start()].strip(" :-")
                    _sp = next((x for x in DBZ_SPECIALS if x[0] in film.lower()), None)
                    canon = _sp[1] if _sp else next((v for k, v in FILM_CANON.items() if k in film.lower()), None)
                    title = canon or f"{fm.group(1)}: {film} {yr.group(0)}"
                    sub = (f"Part {_pj.group(1)} / Part {_pj.group(2)}" if _pj
                           else f"Part {_pt.group(1)}" if _pt else None)
                    season, ep, ep_end = None, None, None
                    if _sp and _sp[2]:
                        _syn, pinned = _sp[2], True
            desc = _syn if pinned else None
            joint_se = _jse          # [[s,e],...] for a joint (multi-segment) episode
            # Per-show override guide (feed numbers the show in an order the DBs don't share).
            #   mode "absolute": index by the feed's absolute episode number (Batman).
            #   mode "se":       key by the feed's season.episode (Garfield; feed S/E == guide S/E).
            gentry = None
            gdef = FIZZ_GUIDE.get(title)
            if gdef and ep is not None:
                mode = gdef.get("mode")
                if mode == "absolute":
                    lst = gdef["eps"]
                    if 1 <= ep <= len(lst):
                        gentry = lst[ep - 1]
                        season, ep = gentry["se"]
                        sub = gentry.get("title") or sub
                elif mode == "se" and season is not None:
                    gentry = gdef["eps"].get(f"{season}.{ep}")
                    if gentry:
                        sub = gentry.get("title") or sub   # season/ep unchanged (feed matches guide)
                elif mode == "name":
                    # resolve the item's episode/segment name, then match by name (feed
                    # numbers on TMDB's grid but the NUMBERING differs from IMDb's).
                    look = sub
                    if not look and season is not None:
                        _d, look = episode_meta(title, season, ep, cache)
                    if look:
                        gentry = _guide_get(gdef, look)
                        if gentry:
                            sub = gentry.get("title") or sub   # S/E left as the feed's
                            if gdef.get("renumber") and gentry.get("se"):
                                season, ep = gentry["se"]       # feed numbering unreliable -> guide's
            elif gdef and gdef.get("mode") == "name" and ep is None and sub:
                # name-mode show with no parsed number but a feed sub-title -> match on it
                gentry = _guide_get(gdef, sub)
                if gentry:
                    sub = gentry.get("title") or sub
                    if gdef.get("renumber") and gentry.get("se"):
                        season, ep = gentry["se"]
            if gentry is not None:
                desc = gentry.get("desc") or None
                if gdef.get("renumber") and gentry.get("se_all") and all(gentry["se_all"]):
                    joint_se = gentry["se_all"]
                    _end, _j = _joint_nums([tuple(x) for x in joint_se])
                    if _end:                         # consecutive ("E37+E38") -> house range "E37-38"
                        season, ep = joint_se[0][0], joint_se[0][1]
                        ep_end, joint_se = _end, None
            elif season is None and sub:                # have episode name, no number -> match it
                season, ep = _name_to_se(title, EP_NAME_ALIAS.get((title, sub), sub), cache)
            if gentry is None and season is not None and not pinned:
                desc, epname = episode_meta(title, season, ep, cache)
                if not sub and epname:                 # fill missing episode name from metadata
                    sub = epname; got_sub += 1
            if title == "Digimon Adventure 02" and season == 1 and ep in AD02_SYNOPSES:
                desc = AD02_SYNOPSES[ep]                # IMDb synopsis; the name stays TMDB's
            if season is not None and (title, season, ep) in EPISODE_SUBS:
                sub = EPISODE_SUBS[(title, season, ep)]
            if desc is None and local_id == "eel-channel" and title in EEL_FIXED_DESC:   # Eel's own blurb
                desc = EEL_FIXED_DESC[title]
            if desc is None and title in FIXED_DESC:    # fixed desc for block/filler programmes
                desc = FIXED_DESC[title]
            if desc is None and title in EEL_SHOW_LOOKUP:   # show-level synopsis, IMDb spelling as backup
                desc = _show_overview_db(title, cache) or None
                if not desc and OMDB_KEY:
                    desc = _omdb_plot(EEL_SHOW_LOOKUP[title] or title, cache, "series") or None
            # Movie fallback: non-episodic entries carrying a (YYYY) in the title or
            # sub-title are films (e.g. "American History X (1998)", or "Teen Titans" +
            # "Trouble in Tokyo (2006)"). Look them up as MOVIES on TMDB. Display title
            # and sub-title are left exactly as-is; only the description is filled.
            if desc is None and season is None and title not in FIXED_DESC and not gdef and TMDB_KEY:
                mq = f"{title}: {sub}" if sub else title
                if re.search(r"\((?:19|20)\d\d\)", mq):
                    _my, _mov = _movie_meta(mq, cache)
                    if _mov:
                        desc = _mov; got_desc += 1
            # Part-marker guardrail (runs AFTER movie detection so a "(YYYY)" is untouched):
            # standardize "(1)/(2)"/"(Part One)"/": Part Four" -> ": Part N" on every channel.
            title = norm_parts(title)
            if sub and not re.fullmatch(r"Part \d+(?: / Part \d+)*", sub):   # "Part 1 / Part 2" is final
                sub = norm_parts(sub).lstrip(": ") or None   # bare "Part 2" sub stays "Part 2"
            if title in NO_SUBTITLE:                      # S/E + desc only, never an episode name
                sub = None
            title, sub = _display(title, sub, season, ep)
            np = ET.Element("programme", {k: prog.get(k) for k in prog.keys()})
            np.set("channel", local_id)
            title, sub = _eel_names(_eel_tidy(title), _eel_tidy(sub))
            ET.SubElement(np, "title", {"lang": "en"}).text = title
            if sub: ET.SubElement(np, "sub-title", {"lang": "en"}).text = sub
            _kith = _kith_desc(season, ep) if title == "The Kids in the Hall" and season is not None else None
            if _kith:                                     # Wikipedia sketch lists beat TMDB's text
                desc = _kith
            if desc:
                for _bad, _good in DESC_TYPOS.items():              # source typos, fixed on the way out
                    desc = desc.replace(_bad, _good)
                if _kith:
                    pass
                elif title in STUNT_LIST:
                    desc = _stunt_split(desc)
                elif title in SKETCH_SPLIT:
                    desc = _sketch_split(desc)
                    if title == "The Whitest Kids U'Know" and not re.match(r"(?i)\s*(?:sketches|skits)", desc):
                        desc = "Sketches: " + desc
                elif title == "In Living Color":
                    desc = _ilc_split(desc)
                desc = _eel_tidy(desc, desc=True)
                ET.SubElement(np, "desc", {"lang": "en"}).text = desc
                got_desc += 1
            if season is not None:
                onscr = f"S{season:02d} E{ep:02d}" + (f"-{ep_end:02d}" if ep_end else "")
                if joint_se and len(joint_se) > 1:     # joint episode: "S07 E14+E16"
                    onscr = f"S{joint_se[0][0]:02d} E{joint_se[0][1]:02d}" + "".join(
                        f"+E{e:02d}" if s_ == joint_se[0][0] else f"+S{s_:02d} E{e:02d}"
                        for s_, e in joint_se[1:])
                ET.SubElement(np, "episode-num", {"system": "onscreen"}).text = onscr
                if ep >= 1 and season >= 1:            # E00 / S00: xmltv_ns has no episode or season 0
                    ET.SubElement(np, "episode-num", {"system": "xmltv_ns"}).text = f"{season-1}.{ep-1}."
            tv.append(np); n += 1
        if n: print(f"  {local_id}: {n} programmes (normalized)")
    if TMDB_KEY: print(f"  descriptions attached: {got_desc} | episode names added: {got_sub}")

_MIST_DASH_SE = re.compile(r"S(\d{1,2})\s*[-–]\s*E(\d{1,2})", re.I)  # "S1 - E5" -> S1E5
_MIST_EPISODE = re.compile(r"episode[\s\-_]*(\d{1,3})", re.I)             # "...episode-17..."
_MIST_LEADNUM = re.compile(r"^(\d{1,2})\s+\D")                            # "10 Damien" -> ep 10

def _mist_se(sub):
    """Extract (season, ep) from a MistLive sub-title. None,None if not episodic."""
    if not sub:
        return None, None
    s = sub.replace("+", " ").replace("_", " ").replace(".", " ")
    s = re.sub(r"\s+", " ", s).strip()
    s = _MIST_DASH_SE.sub(lambda m: f"S{m.group(1)}E{m.group(2)}", s)
    _, _, season, ep, _ = parse_title(s)
    if season is not None:
        return season, ep
    m = _MIST_EPISODE.search(s)                 # bare "episode N" -> S01E N (absolute walk fixes season)
    if m:
        return 1, int(m.group(1))
    m = _MIST_LEADNUM.match(s)                  # leading "NN Title" -> S01E NN
    if m:
        return 1, int(m.group(1))
    return None, None

def _mist_lookup_name(title):
    """Show name for metadata lookup: drop parenthetical tags, apply renames."""
    name = MIST_RENAMES.get(title, title)
    return re.sub(r"\s*\([^)]*\)\s*", " ", name).strip() or name

_MV_MARKER = re.compile(r"(official|music|lyric)\s*(video|visualizer|audio)|\bvisualizer\b", re.I)

def _movie_meta(raw_title, cache):
    """Look up a non-episodic title as a MOVIE on TMDB. Returns (year, overview) or (None,None).
    Strict: exact normalized-title match + real vote count, so music videos/art shorts never match."""
    if not TMDB_KEY:
        return None, None
    if _MV_MARKER.search(raw_title) or " - " in raw_title:   # music video / "Artist - Title" -> not a movie
        return None, None
    ym = re.search(r"\((19|20)\d\d\)", raw_title)
    year = ym.group(0)[1:-1] if ym else None
    clean = re.sub(r"\s*[\(\[][^\)\]]*[\)\]]\s*", " ", raw_title)   # drop (…) and […]
    clean = re.sub(r"\s+", " ", clean).strip()
    if not clean:
        return None, None
    # year-tagged keys carry a "v2" so titles cached as misses under the old,
    # stricter vote rule get one fresh lookup
    key = clean.lower() + (f"|{year}|v2" if year else "")
    if key in cache["tmdb_movies"]:
        rec = cache["tmdb_movies"][key]
        return (rec["y"], rec["o"]) if rec else (None, None)
    params = {"query": clean}
    if year: params["year"] = year
    data = _tmdb_get("/search/movie", **params) or {}
    rec = None
    for res in (data.get("results") or [])[:5]:
        rd = res.get("release_date") or ""
        votes = res.get("vote_count") or 0
        if _norm(res.get("title")) != _norm(clean):
            continue
        if year:
            # a year in the feed is strong evidence: accept small titles (TV specials like
            # the Peanuts ones have only a handful of votes) if TMDB's year is within 1
            if not (rd[:4].isdigit() and abs(int(rd[:4]) - int(year)) <= 1 and votes >= 3):
                continue
        elif votes < 50:
            continue
        rec = {"y": rd[:4] if rd[:4].isdigit() else (year or ""),
               "o": (res.get("overview") or "").strip()}
        break
    cache["tmdb_movies"][key] = rec
    return (rec["y"], rec["o"]) if rec else (None, None)

def build_mist(root, cache):
    """Copy every channel/programme as-is; enrich only the MIST_ENRICH channels."""
    tv = ET.Element("tv", {"generator-info-name": "mistlive-epg-generator"})
    for ch in root.findall("channel"):
        tv.append(ET.fromstring(ET.tostring(ch)))
    kept = enriched = movies = got_desc = got_sub = 0
    for prog in root.findall("programme"):
        cid = prog.get("channel")
        if cid not in MIST_ENRICH:
            tv.append(ET.fromstring(ET.tostring(prog))); kept += 1
            continue
        raw_title = (prog.findtext("title") or "").strip()
        disp_title = MIST_RENAMES.get(raw_title, raw_title)   # keep content tags, fix names
        season, ep = _mist_se(prog.findtext("sub-title"))
        sub = desc = None
        if season is not None:
            lookup = _mist_lookup_name(raw_title)
            desc, epname = episode_meta(lookup, season, ep, cache)
            if epname: sub = epname; got_sub += 1
        if season is None:                                   # not a TV episode -> try MOVIE
            m_year, m_desc = _movie_meta(raw_title, cache)
            if m_year or m_desc:
                np = ET.Element("programme", {k: prog.get(k) for k in prog.keys()})
                mt = disp_title
                if m_year and not re.search(r"\((19|20)\d\d\)", mt):
                    mt = f"{mt} ({m_year})"
                ET.SubElement(np, "title", {"lang": "en"}).text = mt
                if m_desc: ET.SubElement(np, "desc", {"lang": "en"}).text = m_desc
                if m_year: ET.SubElement(np, "date").text = m_year
                ET.SubElement(np, "category", {"lang": "en"}).text = "Movie"
                tv.append(np); movies += 1
            else:                                            # music video / art short -> leave as-is
                tv.append(ET.fromstring(ET.tostring(prog))); kept += 1
            continue
        np = ET.Element("programme", {k: prog.get(k) for k in prog.keys()})
        ET.SubElement(np, "title", {"lang": "en"}).text = disp_title
        if sub: ET.SubElement(np, "sub-title", {"lang": "en"}).text = sub
        if desc:
            ET.SubElement(np, "desc", {"lang": "en"}).text = desc; got_desc += 1
        onscr = f"S{season:02d} E{ep:02d}"
        ET.SubElement(np, "episode-num", {"system": "onscreen"}).text = onscr
        ET.SubElement(np, "episode-num", {"system": "xmltv_ns"}).text = f"{season-1}.{ep-1}."
        tv.append(np); enriched += 1
    print(f"  copied as-is: {kept} | enriched: {enriched} | movies: {movies}")
    if TMDB_KEY: print(f"  descriptions attached: {got_desc} | episode names added: {got_sub}")
    return tv

# ── US-Central fixed-weekly-lineup channels (CCN, NickPicks): show-level synopses ──
# Each schedule file is {weekday: [[start_min, stop_min, "Title"], ...]} in Central local time.
# Schedules repeat weekly; each channel has its own exclusive end horizon.
WEEKLY_START = datetime(2026, 9, 30)    # first Central date to generate (covers "now")

CCN_OUTPUT     = "CCN.xml"
CCN_ID         = "CartoonCartoonsNetwork"
CCN_NAME       = "Cartoon Cartoons Network"
CCN_LOGO       = "https://i.imgur.com/CaeVZxd.png"
CCN_SCHED_FILE = "ccn_schedule.json"
CCN_DAYS       = 30                     # rolling: yesterday -> +30 days, rebuilt every run
# The CCN website keeps its weekly lineup inside its Owncast custom script, as a plain
# {Day: {"HH:MM": "Show"}} object (US Central, 30-min slots). We read it every run, so
# the guide follows the site; ccn_schedule.json is refreshed from it and is the fallback.
CCN_LIVE_URL   = "https://cartooncartoons.thatsoretro.com/customjavascript"
CCN_RENAMES    = {                       # site title -> our guide title
    "Cartoon Theatre": "Cartoon Theater",
    "DragonBall": "Dragon Ball",
    "DragonBall Z": "Dragon Ball Z",
    "Fullmetal Alchemist Brotherhood": "Fullmetal Alchemist: Brotherhood",
    "G Gundam": "Mobile Fighter G Gundam",
    "Gundam Series": "Mobile Fighter G Gundam",
    "G.I. Joe: American Hero ('89)": "G.I. Joe: American Hero (1989)",
    "G.I. Joe: Real American Hero ('83)": "G.I. Joe: Real American Hero (1983)",
    "Justice League/Unlimited": "Justice League Unlimited",
    "Mobile Suit Gundam series": "Mobile Suit Gundam",
    "New Scooby-Doo Movies": "The New Scooby-Doo Movies",
    "Scooby-Doo Movies": "The New Scooby-Doo Movies",
    "Real Advs of Jonny Quest": "Real Adventures of Jonny Quest",
    "Scooby and Scrappy": "Scooby and Scrappy-Doo",
    "Scooby-Doo! Mystery Inc.": "Scooby-Doo! Mystery Incorporated",
    "Superman: Animated Series": "Superman: The Animated Series",
    "TMNT 2K3": "Teenage Mutant Ninja Turtles (2003)",
    "Teenage Mutant Ninja Turtles 2K3": "Teenage Mutant Ninja Turtles (2003)",
    "The Batman": "The Batman (2004)",
    "Transformers '84": "Transformers (1984)",
    "Transformers ('01)": "Transformers (2001)",
    "Voltron Series": "Voltron (1984)",
}

NICK_OUTPUT     = "NickPicks.xml"
NICK_ID         = "NickPicks"
NICK_NAME       = "NickPicks"
NICK_LOGO       = "https://i.imgur.com/6is9eGi.png"
NICK_SCHED_FILE = "nickpicks_schedule.json"
NICK_DAYS       = 60                     # rolling window (perpetual weekly loop)

TSD_OUTPUT     = "ThatsSoDisney.xml"
TSD_ID         = "ThatsSoDisney"
TSD_NAME       = "That's So Disney"
TSD_LOGO       = ""                        # no logo
TSD_SCHED_FILE = "thatssodisney_schedule.json"
TSD_DAYS       = 60                     # rolling window (perpetual weekly loop)

# ── November 2026 marathon month (Nick Picks + That's So Disney) ──
# Both channels run marathons/specials all November instead of their normal week
# (the .ics calendars are the NORMAL week). Every Central date below is covered by
# two 12h filler blocks; the normal weekly grid takes over again at 12:00 AM
# Central on Dec 1. To end/extend early, change the date range.
def _month_filler(first, last, title, desc):
    d, last = datetime.strptime(first, "%Y-%m-%d"), datetime.strptime(last, "%Y-%m-%d")
    out = {}
    while d <= last:
        out[d.strftime("%Y-%m-%d")] = [[0, 720, title, desc], [720, 1440, title, desc]]
        d += timedelta(days=1)
    return out

NICK_SPECIALS = _month_filler("2026-11-01", "2026-11-30", "Non-Stop Nick",
    "No schedule, just streaks."
    "\n\n"
    "All November, NickPicks runs back-to-back marathons and specials, from SNICK-era classics "
    "and Nicktoons to TeenNick favorites and Nick at Nite late-night sitcoms, stacked episode "
    "after episode."
    "\n\n"
    "Grab the remote and settle in.")
TSD_SPECIALS = _month_filler("2026-11-01", "2026-11-30", "That's So Marathon",
    "November's one long bonanza. Back-to-back marathons of Disney Channel favorites, "
    "Zoog-era classics and Disney Afternoon toons."
    "\n\n"
    "Pick a show. Stay a while.")

RB_OUTPUT     = "RetroBlast.xml"
RB_ID         = "RetroBlast"
RB_NAME       = "RetroBlast"
RB_LOGO       = "https://i.imgur.com/m9GHMe9.png"
RB_SCHED_FILE = "retroblast_schedule.json"
RB_DAYS       = 30                      # rolling window (Fall weekly grid, US Eastern)
# One-off airings on specific (Eastern) dates, laid over the weekly grid. Rows are
# [start_min, stop_min, title, desc, sub-title(optional)]; any grid show they overlap
# is trimmed or dropped. Times are minutes from local midnight of that date.
JOHNNY_BRAVO_XMAS = ("On Christmas Eve, Johnny realizes he forgot to mail his and Momma's wish lists "
    "to Santa. To make sure he gets all the \"free stuff\" he's been looking forward to, Johnny heads to "
    "the North Pole himself, has the holiday adventure of a lifetime and learns the true meaning of "
    "Christmas.")
ADULT_XMAS = ("For the insomniacs, the night owls and anyone hiding from their in-laws: Santa's "
    "naughty list gets its own time slot. Futurama, Robot Chicken, Family Guy, Aqua Teen and the rest "
    "of the after-hours crew unwrap their twisted Christmas episodes, served after bedtime."
    "\n\nLights low, eggnog spiked.")
JINGLE_JANGLE = ("After discovering he's getting clothes for Christmas, Eddy tries to weasel his way "
    "into the holidays of the other children to ensure he gets good presents. Meanwhile, the Kanker "
    "sisters follow a light reminiscent of the Star of Bethlehem, while Ed and Edd try to teach Eddy "
    "the true spirit of Christmas.")
POWERPUFF_XMAS = ("Princess tries to steal Christmas from the children of the world, and the Powerpuff "
    "Girls come to the rescue.")
BILLY_MANDY_XMAS = ("Santa has been turned into a vampire, and only Billy and Mandy can turn him back "
    "and save Christmas.")
FOSTERS_XMAS = ("When various imaginary Santa Clauses are brought to Foster's, Mac begins to lose faith "
    "in Santa's existence. It's up to Bloo and the others to help restore Mac's belief in him. "
    "Meanwhile, Bloo learns that Mr. Herriman is only giving one present to everyone and, in typical "
    "Bloo fashion, tries to make him hand out more presents.")
GRANDMA_XMAS = "A young boy sets out to find his missing grandmother and prove that Santa Claus is real."
FALALA_ED = "Ed becomes convinced that Santa Claus is watching him and refuses to do anything naughty."
POKEMON_XMAS = ("Ash, Brock and Misty try to get a Jynx back to its trainer at the North Pole. Meanwhile, "
    "Team Rocket try to capture the Jynx and steal all of the Christmas presents.")
BATMAN_XMAS = ("On Christmas Eve, the Joker hijacks Gotham's airwaves for a twisted holiday special, "
    "forcing Batman and Robin to race to rescue his hostages before midnight.")
NUTCRACKER_SCOOB = ("Everyone is excited for the school Christmas pageant until a ghost starts haunting the "
    "rehearsals.")
TJ_XMAS = ("It's snowy and cold outside, and warm inside where Jerry squeezes past a mousetrap to cavort "
    "under a present-laden Christmas tree. Mistaking the sleeping Tom for a plush toy, Jerry wakes him "
    "and a mad chase ensues.")
DEXTER_XMAS = ("Dee Dee uses the lab computer to send her wish list to Santa Claus, but Dexter mocks her "
    "because he doesn't believe in Santa.")
XMAS_STREAM = ("Two days, no breaks, all Christmas. RetroBlast runs a nonstop holiday marathon from "
    "Christmas Eve through Christmas Day, packed with cartoon classics, holiday specials and the movies "
    "that make the season."
    "\n\nPull up a blanket. We'll take it from here.")
RB_SPECIALS = {
    # Mon Nov 2, from 7 PM: Looney Tunes Cartoons mini marathon, then X-Men (2000)
    "2026-11-02": [
        [1140, 1200, "Looney Tunes Cartoons",
         "A special mini marathon of Looney Tunes Cartoons, shown in honor of Eric Bauza."],
        [1200, 1305, "X-Men (2000)",
         "Wolverine and Rogue are drawn into the war between Professor X's X-Men and Magneto's "
         "Brotherhood of Mutants. Shown in honor of Patrick Stewart."],
    ],
    # Cartoon Theater (Sat/Sun 12:10-2:15 PM)
    "2026-11-01": [[730, 855, "The Nightmare Before Christmas (1993)",
        "Jack Skellington, the Pumpkin King of Halloween Town, stumbles into Christmas Town and "
        "decides to take over the holiday."]],
    "2026-11-07": [
        [730, 775, "Class of 3000",
         "In the series premiere, music star Sunny Bridges comes home to Atlanta and becomes a "
         "music teacher at the Westley School of Performing Arts.", "Home"],
        [775, 855, "Foster's Home for Imaginary Friends",
         "In this feature-length special, Wilt suddenly leaves Foster's, and Mac and the gang set "
         "out to find him and uncover the story of his past.", "Good Wilt Hunting"],
    ],
    "2026-11-08": [
        [0, 100, "The Wizard of Oz (1939)",
         "Swept away by a tornado to the land of Oz, Dorothy follows the yellow brick road to find "
         "the Wizard who can send her home."],
        [730, 855, "Beauty and the Beast (1991)",
         "A bright young woman named Belle takes her father's place as the prisoner of a cursed "
         "Beast, and finds the kind heart hidden beneath."],
    ],
    "2026-11-14": [[730, 855, "An American Tail (1986)",
        "Fievel Mousekewitz, a young Russian mouse, is separated from his family on the voyage to "
        "America and sets out to find them in New York City."]],
    "2026-11-15": [
        [0, 100, "Wicked: Slime Tutorial with the Original Broadway Cast",
         "The original Broadway cast recording of Wicked, presented in its famous slime tutorial "
         "form, as part of an Oz-themed month of late night movies."],
        [730, 855, "The Prince of Egypt (1998)",
         "The animated story of Moses, raised as a prince of Egypt, who discovers his true "
         "heritage and leads the Hebrew people to freedom."],
    ],
    "2026-11-21": [
        [730, 790, "Tom and Jerry & the Wizard of Oz (2011)",
         "Tom and Jerry join Dorothy and Toto on the yellow brick road to the Emerald City."],
        [790, 855, "Camp Lazlo",
         "Camp Lazlo's feature-length special, starring Lazlo, Raj, Clam and the rest of Camp "
         "Kidney.", "Where's Lazlo?"],
    ],
    "2026-11-22": [
        [0, 100, "Return to Oz (1985)",
         "Dorothy returns to a ruined Oz and, with a band of new friends, must save it from the "
         "Nome King and the wicked Princess Mombi."],
        [730, 810, "Tom & Jerry: Back to Oz (2016)",
         "Tom and Jerry return to Oz with Dorothy to stop the Gnome King from taking over the land."],
        [810, 855, "Samurai Jack",
         "How the evil Aku first came to Earth, and how Jack's father defeated him, setting the "
         "stage for Jack's quest.", "The Birth of Evil"],
    ],
    "2026-11-28": [[730, 855, "Mobile Suit Gundam Wing: Endless Waltz (1998)",
        "A year after the war, the Gundam pilots are drawn back into battle when a new rebellion "
        "threatens the fragile peace between Earth and the colonies."]],
    "2026-11-29": [
        [0, 100, "The Rocky Horror Picture Show (1975)",
         "Newly engaged Brad and Janet seek help at a strange castle on a stormy night and meet "
         "the outrageous Dr. Frank-N-Furter."],
        [730, 855, "The Polar Express (2004)",
         "On Christmas Eve, a young boy boards a mysterious train bound for the North Pole."],
    ],    # Saturday Midnight Movies (Sat night 12 AM = Sunday 00:00), full runtimes
    "2026-12-06": [
        [0, 126, "Batman Returns (1992)",
         "While Batman deals with a deformed man calling himself the Penguin wreaking havoc across "
         "Gotham with the help of a cruel businessman, a female employee of the latter becomes the "
         "Catwoman with her own vendetta."],
        # Holiday Rush (Sundays from 6:50 PM): first special stretched back to the block start
        [1130, 1180, "Batman: The Animated Series: Christmas with the Joker (1992)",
         "On Christmas Eve, the Joker hijacks Gotham's airwaves for a twisted holiday special, "
         "forcing Batman and Robin to race to rescue his hostages before midnight."],
        [1180, 1205, "X-Men: The Animated Series: Have Yourself a Morlock Little X-Mas (1995)",
         "Storm and a grouchy, humbug Wolverine go last-minute shopping in Manhattan, only to be "
         "caught in a life-or-death crisis involving Leech, the littlest Morlock."],
        [1205, 1230, "Pokémon: Holiday Hi-Jynx (1998)",
         "Ash, Brock and Misty try to get a Jynx back to its trainer at the North Pole. Meanwhile, "
         "Team Rocket try to capture the Jynx and steal all of the Christmas presents."],
        [1230, 1325, "Tokyo Godfathers (2003)",
         "On Christmas Eve, three homeless people living on the streets of Tokyo discover a "
         "newborn baby among the trash and set out to find its parents."],
        [1325, 1350, "Digimon Adventure 02: A Very Digi Christmas (2000)",
         "As Christmas approaches, the DigiDestined take on a festive mood. Ken goes so far as to "
         "throw a party, the first time he's been truly happy in a long time. The younger group "
         "brings the Digimon partners of the original DigiDestined into the real world. However, "
         "their holiday cheer ends when control spires and rampaging Digimon appear worldwide."],
        [1350, 1380, "Hamtaro: Merry Christmas! (2000)",
         "It's Christmastime! Boss and Snoozer want to get a gift from Santa. The Ham-Hams decide "
         "to help and everyone gets gifts from the hamster-Santa. Meanwhile, Laura wants a "
         "dollhouse for her gift."],
    ],
    "2026-12-07": [
        [1155, 1260, "The Polar Express (2004)",
         "On Christmas Eve, a young boy embarks on a magical adventure to the North Pole on the "
         "Polar Express, while learning about friendship, bravery, and the spirit of Christmas."],
        [1260, 1305, "The Powerpuff Girls: 'Twas the Fight Before Christmas (2003)", POWERPUFF_XMAS],
        [1305, 1316, "Ed, Edd n Eddy: Fa, La, La, La, Ed (2000)",
         "Ed becomes convinced that Santa Claus is watching him and refuses to do anything naughty."],
    ],
    "2026-12-08": [
        [1155, 1200, "The Grim Adventures of Billy & Mandy: Billy & Mandy Save Christmas (2005)", BILLY_MANDY_XMAS],
        [1200, 1225, "Class of 3000 Christmas Special (2007)",
         "Li'l D tries to get off Santa's naughty list just in time for Christmas."],
        [1225, 1236, "Dexter's Laboratory: Dexter vs. Santa's Claws (1998)",
         "Dee Dee uses the lab computer to send her wish list to Santa Claus, but Dexter mocks her "
         "because he doesn't believe in Santa."],
        [1236, 1358, "Home Alone 2: Lost in New York (1992)",
         "Kevin is separated from his family again when he accidentally boards a flight to New "
         "York City during a Christmas trip to Miami. However, he crosses paths with the same "
         "burglars, who now plan to rob a toy store on Christmas Eve."],
    ],
    # Christmas specials, from 7:15 PM. Specials REPLACE grid time (nothing is pushed back):
    # the grid show they overlap is trimmed and resumes when the last special ends
    "2026-12-09": [
        [1155, 1210, "Rudolph the Red-Nosed Reindeer (1964)",
         "A young reindeer, Rudolph, lives at the North Pole. His father is one of Santa's reindeer "
         "and it is expected that Rudolph will eventually be one too. However, he has a feature "
         "which is a setback and causes him to be ostracized: his red nose."],
        [1210, 1235, "Frosty the Snowman (1969)",
         "A living snowman and a little girl struggle to elude a greedy magician who is after the "
         "snowman's magic hat."],
        [1235, 1305, "The Year Without a Santa Claus (1974)",
         "When a weary and discouraged Santa Claus considers skipping his Christmas Eve run one "
         "year, Mrs. Claus and his elves set out to change his mind."],
    ],
    "2026-12-10": [
        [1155, 1277, "Home Alone 2: Lost in New York (1992)",
         "Kevin is separated from his family again when he accidentally boards a flight to New "
         "York City during a Christmas trip to Miami. However, he crosses paths with the same "
         "burglars, who now plan to rob a toy store on Christmas Eve."],
        [1277, 1302, "Foster's Home for Imaginary Friends: A Lost Claus (2005)",
         "When various imaginary Santa Clauses are brought to Foster's, Mac begins to lose faith "
         "in Santa's existence. It's up to Bloo and the others to help restore Mac's belief in "
         "him. Meanwhile, Bloo learns that Mr. Herriman is only giving one present to everyone "
         "and, in typical Bloo fashion, tries to make him hand out more presents."],
        [1302, 1323, "Johnny Bravo: A Johnny Bravo Christmas (2001)", JOHNNY_BRAVO_XMAS],
    ],
    "2026-12-11": [
        [1155, 1170, "Tom and Jerry: The Night Before Christmas (1941)",
         "It's snowy and cold outside, and warm inside where Jerry squeezes past a mousetrap to "
         "cavort under a present-laden Christmas tree. Mistaking the sleeping Tom for a plush toy, "
         "Jerry wakes him and a mad chase ensues."],
        [1170, 1200, "Johnny Bravo: A Johnny Bravo Christmas (2001)", JOHNNY_BRAVO_XMAS],
        [1200, 1215, "Dexter's Laboratory: Dexter vs. Santa's Claws (1998)",
         "Dee Dee uses the lab computer to send her wish list to Santa Claus, but Dexter mocks her "
         "because he doesn't believe in Santa."],
        [1215, 1260, "The Powerpuff Girls: 'Twas the Fight Before Christmas (2003)", POWERPUFF_XMAS],
        [1260, 1290, "Ed, Edd n Eddy's Jingle Jingle Jangle (2004)",
         "After discovering he's getting clothes for Christmas, Eddy tries to weasel his way into "
         "the holidays of the other children to ensure he gets good presents. Meanwhile, the "
         "Kanker sisters follow a light reminiscent of the Star of Bethlehem, while Ed and Edd "
         "try to teach Eddy the true spirit of Christmas."],
        [1290, 1320, "Sheep in the Big City: Home for the Baa-lidays (2000)",
         "Sheep returns to the farm for the holidays."],
        [1320, 1350, "Courage the Cowardly Dog: The Snowman Cometh (2000)",
         "Courage, Muriel and Eustace take an Arctic vacation. Under the threat of global warming, "
         "an evil snowman tries to save himself by stealing the human \"anti-melting\" gene from "
         "them."],
        [1350, 1380, "Ed, Edd n Eddy: Fa, La, La, La, Ed / Look Before You Ed (2000 / 2008)",
         "Ed becomes convinced that Santa Claus is watching him and refuses to do anything "
         "naughty. / Jimmy and Double D start a safety club."],
    ],
    "2026-12-13": [
        [0, 106, "Gremlins (1984)",
         "After receiving an exotic small animal as a Christmas gift, a young man inadvertently "
         "breaks three important rules concerning his new pet, which unleashes a horde of "
         "malevolently mischievous creatures on a small town."],
        [1130, 1186, "The Powerpuff Girls: 'Twas the Fight Before Christmas (2003)", POWERPUFF_XMAS],
        [1186, 1200, "Courage the Cowardly Dog: The Nutcracker (2002)",
         "Courage, Muriel, and Eustace get locked inside a junkyard at night. Courage finds a "
         "nutcracker toy and uses it to fight off two ballet-dancing rats trying to cook and eat "
         "Muriel and Eustace."],
        [1200, 1225, "The New Scooby-Doo Mysteries: The Nutcracker Scoob (1984)",
         "Everyone is excited for the school Christmas pageant until a ghost starts haunting the "
         "rehearsals."],
        [1225, 1323, "Yogi's First Christmas (1980)",
         "Yogi, Boo Boo and Cindy are awakened from hibernation and join their friends' Christmas "
         "activities while interfering with two villains' efforts to ruin the holiday."],
        [1323, 1345, "Ed, Edd n Eddy's Jingle Jingle Jangle (2004)", JINGLE_JANGLE],
        [1345, 1380, "Camp Lazlo: Kamp Kringle (2007)",
         "Santa vacations at Camp Kidney after his workshop is destroyed, but soon decides not to "
         "return home or resume toy making."],
    ],
    "2026-12-14": [
        [1155, 1180, "Rugrats: Passover (1995)",
         "Boris, Tommy's grandfather, tells the kids the story of Passover when they become locked "
         "in the attic during a Seder."],
        [1180, 1205, "Rugrats: A Rugrats Kwanzaa (2001)",
         "When Aunt T. visits the Carmichaels to celebrate Kwanzaa, she tells Susie the holiday is "
         "a time to honor the legacy of our great people."],
        [1205, 1230, "SpongeBob SquarePants: It's a SpongeBob Christmas! (2012)",
         "Plankton, Mr. Krabs' nemesis, vows to get his Christmas wish, the Krusty Krab's secret "
         "Krabby Patty formula, by turning everyone in Bikini Bottom bad with the help of his "
         "special jerktonium-laced fruitcake."],
        [1230, 1260, "The Fairly OddParents: Christmas Every Day! (2001)",
         "Everyone loves Christmas. Who wouldn't want to celebrate it every day? Apparently the "
         "whole world, that's who."],
        [1260, 1305, "Danny Phantom: The Fright Before Christmas (2005)",
         "When Danny destroys the only copy of a ghostly Christmas story, the book's author turns "
         "him into the main character of a new Yuletide tale, making Danny hate Christmas even more."],
    ],
    "2026-12-15": [
        [1155, 1200, "Grandma Got Run Over by a Reindeer (2000)",
         "A young boy sets out to find his missing grandmother and prove that Santa Claus is real."],
        [1200, 1230, "A Charlie Brown Christmas (1965)",
         "Depressed at the commercialism he sees around him, Charlie Brown tries to find a deeper "
         "meaning to Christmas."],
        [1230, 1260, "How the Grinch Stole Christmas! (1966)",
         "A grumpy hermit hatches a plan to steal Christmas from the Whos of Whoville."],
        [1260, 1305, "Animaniacs: Very Special Opening / A Christmas Plotz / Little Drummer Warners (1993)",
         "The Warners do their version of Charles Dickens' A Christmas Carol. / The Warners act out "
         "the nativity story to the tunes of \"Silent Night\", \"We Three Kings\", \"O Little Town "
         "of Bethlehem\", \"Away in a Manger\" and \"The Little Drummer Boy\"."],
    ],
    "2026-12-16": [
        [1155, 1180, "Ed, Edd n Eddy's Jingle Jingle Jangle (2004)", JINGLE_JANGLE],
        [1180, 1305, "How the Grinch Stole Christmas (2000)",
         "On the outskirts of Whoville lives a green, revenge-seeking Grinch who plans to ruin "
         "Christmas for all of the citizens of the town."],
    ],
    "2026-12-17": [
        [1155, 1180, "The Town Santa Forgot (1993)",
         "Dick Van Dyke narrates the story of Jeremy Creek, a spoiled boy who has more toys than "
         "anyone in his neighborhood but always wants more. When his parents tell him he has too "
         "many, he writes Santa the longest Christmas list St. Nick has ever received. Santa decides "
         "no child could want that much and takes \"Jeremy Creek\" for a place, and on Christmas Eve "
         "he delivers every toy to an impoverished swamp town of that name that had never been on "
         "his route. Jeremy doesn't get a single thing he asked for, but he gets something far "
         "better when he learns that giving beats receiving."],
        [1180, 1230, "The Christmas Dinosaur (2004)",
         "Dinosaur-obsessed Jason Barnes can't wait for Christmas, so he sneaks open a present "
         "early, hoping for the robotic dinosaur toy he's been dreaming of. Instead, he finds a "
         "petrified dinosaur egg. It hatches, and the baby dinosaur starts growing at an alarming "
         "rate. Now Jason has to keep it hidden from his parents and find it a bigger home, all "
         "while racing to reunite it with its family before Christmas."],
        [1230, 1305, "The Grim Adventures of Billy & Mandy: Billy & Mandy Save Christmas (2005)", BILLY_MANDY_XMAS],
    ],
    # Fridays Christmas: starts 6:50 PM, so Naruto/Shippuden does not air (this Friday only)
    "2026-12-18": [
        [1130, 1155, "Codename: Kids Next Door: Operation N.A.U.G.H.T.Y. (2005)",
         "When the Kids Next Door discover a plan to ruin Christmas, they must team up with Elfa "
         "Strike to save the day."],
        [1155, 1180, "Foster's Home for Imaginary Friends: A Lost Claus (2005)", FOSTERS_XMAS],
        [1180, 1205, "Hi Hi Puffy AmiYumi",
         "Japanese rock stars Ami and Yumi deal with fame, their fans and the wild adventures that "
         "come with life on the road."],
        [1205, 1255, "Olive, the Other Reindeer (1999)",
         "When an injured reindeer threatens to ground Santa's Christmas flight, a young, "
         "Christmas-loving dog named Olive becomes convinced she has what it takes to join the team "
         "and save Christmas."],
        [1255, 1305, "Grandma Got Run Over by a Reindeer (2000)", GRANDMA_XMAS],
        [1305, 1330, "Ed, Edd n Eddy: Fa, La, La, La, Ed / Look Before You Ed (2000 / 2008)",
         FALALA_ED + " / Jimmy and Double D start a safety club."],
        [1330, 1380, "The Powerpuff Girls: 'Twas the Fight Before Christmas (2003)", POWERPUFF_XMAS],
    ],
    "2026-12-20": [
        [1130, 1180, "Pokémon: Holiday Hi-Jynx (1998)", POKEMON_XMAS],
        [1180, 1205, "Batman: The Animated Series: Christmas with the Joker (1992)", BATMAN_XMAS],
        [1205, 1325, "The Star Wars Holiday Special (1978)",
         "Han Solo and Chewbacca dodge the Empire to get Chewie home to Kashyyyk, where his family "
         "is waiting to celebrate Life Day, the Wookiees' most important holiday."],
        [1325, 1380, "The Grim Adventures of Billy & Mandy: Billy & Mandy Save Christmas (2005)", BILLY_MANDY_XMAS],
    ],
    # TODO(Taqi): check Dec 21 visually later (Tom and Jerry short stretched to 9:45)
    "2026-12-21": [
        [1155, 1245, "Casper's Haunted Christmas (2000)",
         "Ordered by Kibosh, king of the ghosts, to scare at least one person before Christmas Day, "
         "Casper would rather celebrate the holiday with the Jollimore family, so the Ghostly Trio "
         "call in his look-alike cousin Spooky to do the scaring for him."],
        [1245, 1270, "The New Scooby-Doo Mysteries: The Nutcracker Scoob (1984)", NUTCRACKER_SCOOB],
        [1270, 1281, "Ed, Edd n Eddy: Fa, La, La, La, Ed (2000)", FALALA_ED],
        [1281, 1305, "Tom and Jerry: The Night Before Christmas (1941)", TJ_XMAS],
    ],
    "2026-12-22": [
        [1155, 1245, "Mobile Suit Gundam Wing: Endless Waltz (1998)",
         "A year after the war, the Gundam pilots send their mobile suits into the sun, believing "
         "peace has finally come. But when Relena is kidnapped and a secret army rises behind "
         "Mariemaia, the young heir of Treize Khushrenada, the pilots must suit up for one last "
         "battle."],
        [1245, 1305, "The Powerpuff Girls: 'Twas the Fight Before Christmas (2003)", POWERPUFF_XMAS],
    ],
    "2026-12-23": [
        [1155, 1252, "Elf (2003)",
         "Raised by Papa Elf at the North Pole, Buddy comes to realize he doesn't fit in with the "
         "other elves. Determined to find where he belongs, he heads to New York City in search of "
         "his birth father. With help from Jovie, a department store elf, Buddy sets out to teach "
         "his dad and the whole city the true meaning of Christmas, and to prove that Santa really "
         "exists."],
        [1252, 1294, "Elf: Buddy's Musical Christmas (2014)",
         "Raised at the North Pole, Buddy heads to New York City in search of the human father he "
         "never knew, spreading Christmas joy and inspiring everyone he meets along the way. This "
         "stop-motion musical features the voices of Jim Parsons and Mark Hamill."],
        [1294, 1305, "Dexter's Laboratory: Dexter vs. Santa's Claws (1998)", DEXTER_XMAS],
        [1380, 1405, "Seinfeld: The Strike (1997)",
         "Kramer heads back to work after a 12-year bagel strike, Frank Costanza revives Festivus, "
         "the holiday he invented, and Elaine tries to get back the nearly full free-sub card she "
         "handed a man along with a fake phone number."],
    ],
    # Holiday Rush: 48 Hours of Christmas (sheet: "48 Hour Christmas Stream"): placeholder (start time unconfirmed), Christmas Eve + Day, 12h blocks
    "2026-12-24": [[0, 720, "Holiday Rush: 48 Hours of Christmas", XMAS_STREAM],
                   [720, 1440, "Holiday Rush: 48 Hours of Christmas", XMAS_STREAM]],
    "2026-12-25": [[0, 720, "Holiday Rush: 48 Hours of Christmas", XMAS_STREAM],
                   [720, 1440, "Holiday Rush: 48 Hours of Christmas", XMAS_STREAM]],
}

# December 2026 sheet: "Christmas Adult Specials" replace the grid at 11 PM (Mon-Thu 25 min,
# Fri to midnight) and at 2:05 AM Tue-Fri. Added per date so January falls back to the grid.
def _rb_adult_xmas(first, last, skip=(), skip_late=()):
    d = first
    while d <= last:
        key, wd = d.isoformat(), d.weekday()
        if key in skip:
            d += timedelta(days=1); continue
        add = []
        if key not in skip_late:
            if wd <= 3: add.append([1380, 1405, "Christmas Adult Specials", ADULT_XMAS])
            if wd == 4: add.append([1380, 1440, "Christmas Adult Specials", ADULT_XMAS])
        if 1 <= wd <= 4: add.append([125, 150, "Christmas Adult Specials", ADULT_XMAS])
        if add:
            RB_SPECIALS[key] = sorted(RB_SPECIALS.get(key, []) + add, key=lambda r: r[0])
        d += timedelta(days=1)

_rb_adult_xmas(datetime(2026, 12, 7).date(), datetime(2026, 12, 31).date(),
               skip={"2026-12-24", "2026-12-25"},   # 48 Hour Christmas Stream
               skip_late={"2026-12-23"})            # Seinfeld: The Strike at 11 PM

def fetch_ccn_live():
    """Read CCN's weekly lineup from the site's custom script. Returns the same
    {weekday: [[start_m, stop_m, title], ...]} shape as ccn_schedule.json, or None."""
    WD = ["Monday","Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"]
    try:
        r = requests.get(CCN_LIVE_URL, timeout=30, headers={"User-Agent": "Mozilla/5.0"})
        r.raise_for_status()
        m = re.search(r"const\s+schedule\s*=\s*(\{.*?\n\s*\});", r.text, re.S)
        if not m:
            print("  CCN live: schedule object not found in the site script - using ccn_schedule.json"); return None
        lit = re.sub(r'(^|[{,]\s*)([A-Za-z_]\w*)\s*:', lambda x: f'{x.group(1)}"{x.group(2)}":', m.group(1), flags=re.M)
        lit = re.sub(r",(\s*[}\]])", r"\1", lit)
        raw = json.loads(lit)
    except Exception as e:
        print(f"  CCN live: unavailable ({e}) - using ccn_schedule.json"); return None
    out, new_titles = {}, set()
    for d in WD:
        slots = raw.get(d) or {}
        runs = []
        for hhmm in sorted(slots):
            try:
                h, mi = map(int, hhmm.split(":"))
            except ValueError:
                continue
            title = html.unescape(str(slots[hhmm])).strip()
            if not title:
                continue
            title = CCN_RENAMES.get(title, title)
            st = h * 60 + mi
            if runs and runs[-1][2] == title and runs[-1][1] == st:
                runs[-1][1] = st + 30                  # same show continues: one longer programme
            else:
                runs.append([st, st + 30, title])
        out[d] = runs
    covered = sum(b - a for runs in out.values() for a, b, _ in runs)
    if covered < 7 * 1440 * 0.9:                       # sanity: a broken/partial read keeps the fallback
        print(f"  CCN live: only {covered // 60}h of 168h parsed - using ccn_schedule.json"); return None
    return out

def _local_to_utc(dt, zone):
    """Naive local wall time -> naive UTC, with real DST rules for any year."""
    return dt.replace(tzinfo=ZoneInfo(zone)).astimezone(timezone.utc).replace(tzinfo=None)

def _central_to_utc(dt):
    """US Central -> UTC (CDT -5 / CST -6, switches automatically every year)."""
    return _local_to_utc(dt, "America/Chicago")

def _eastern_to_utc(dt):
    """US Eastern -> UTC (EDT -4 / EST -5, switches automatically every year)."""
    return _local_to_utc(dt, "America/New_York")

def _rolling(days, zone="America/Chicago"):
    """(start, end) local dates: yesterday through +days, so the guide never runs out."""
    today = datetime.now(ZoneInfo(zone)).replace(tzinfo=None, hour=0, minute=0, second=0, microsecond=0)
    return today - timedelta(days=1), today + timedelta(days=days)

# Display title -> name to search when the schedule's title is abbreviated/non-canonical
SYN_ALIAS = {
    "Dennis the Menace ('86)": "Dennis the Menace (1986)",
    "Hellsing": "Hellsing (2001)",   # disambiguate to the 2001 series for lookup; title stays "Hellsing"
}

# ── OMDb (IMDb plots) — first choice for CCN, RetroBlast, NickPicks, TSD ─────────────────
# Free OMDb keys allow ~1,000 calls/day and the same key may be shared with other
# repos, so calls are capped per run; results (hits AND misses) live in
# desc_cache.json["omdb_syn"] and are re-checked after OMDB_TTL_DAYS.
OMDB_KEY        = os.environ.get("OMDB_API_KEY", "").strip()
OMDB_RUN_BUDGET = int(os.environ.get("OMDB_BUDGET", "150"))
OMDB_TTL_DAYS   = 60
OMDB_CHANNELS   = {"CartoonCartoonsNetwork", "RetroBlast", "NickPicks", "ThatsSoDisney"}
_omdb_left      = OMDB_RUN_BUDGET
_omdb_stats     = {"calls": 0, "hits": 0}

def _omdb_get(**params):
    global _omdb_left
    if not OMDB_KEY or _omdb_left <= 0:
        return None
    _omdb_left -= 1; _omdb_stats["calls"] += 1
    try:
        r = requests.get("https://www.omdbapi.com/", params={"apikey": OMDB_KEY, **params}, timeout=20)
        j = r.json()
        if str(j.get("Error", "")).lower().startswith("request limit"):
            _omdb_left = 0; return None
        return j
    except Exception:
        return None

def _cut(plot):
    """IMDb short plots that run long are cut mid-word with '...' ("took on the brut...")."""
    return plot.rstrip().endswith(("...", "\u2026"))

def _omdb_full(plot, imdb_id):
    """A cut short plot -> IMDb's full plot (one extra call). Still cut, or no budget -> ""
    so the TMDB/TVmaze/TVDB fallback writes the description instead."""
    if not plot or not _cut(plot):
        return plot
    if imdb_id:
        j = _omdb_get(i=imdb_id, plot="full") or {}
        full = (j.get("Plot") or "").strip()
        if full and full != "N/A" and not _cut(full):
            return full
    return ""

def _omdb_plot(title, cache, kind="series"):
    """IMDb short plot for a show (kind='series') or film (kind='movie') via OMDb.
    Returns the plot, "" if OMDb has none, or None if not looked up this run."""
    store = cache.setdefault("omdb_syn", {})
    key = f"{kind}|{title}"
    ent = store.get(key)
    if ent and time.time() - ent.get("t", 0) < OMDB_TTL_DAYS * 86400 and not _cut(ent.get("p", "")):
        return ent.get("p", "")
    lookup = SYN_ALIAS.get(title, title)
    ym = re.search(r"\((19|20)\d\d\)", lookup)
    year = ym.group(0)[1:-1] if ym else None
    clean = re.sub(r"\s*\([^)]*\)\s*", " ", lookup).strip() or lookup   # drop (YYYY) / (Detective Conan) etc.
    q = {"t": clean, "type": kind, "plot": "short"}
    if year: q["y"] = year
    j = _omdb_get(**q)
    if j is None:
        return None                                   # out of budget / no key: try again next run
    if j.get("Response") != "True":                   # exact title missed -> search, take the best match
        s = _omdb_get(s=clean, type=kind, **({"y": year} if year else {}))
        if s is None:
            return None
        hits = s.get("Search") or []
        if hits:
            j = _omdb_get(i=hits[0]["imdbID"], plot="short") or {}
    plot = (j.get("Plot") or "").strip()
    if plot in ("N/A", ""):
        plot = ""
    plot = _omdb_full(plot, j.get("imdbID", ""))
    store[key] = {"t": time.time(), "p": plot, "id": j.get("imdbID", "")}
    if plot: _omdb_stats["hits"] += 1
    return plot

def _omdb_episode(show, season, ep, cache):
    """IMDb episode (plot, name) via OMDb. ("", "") if unknown/out of budget (retried next run)."""
    store = cache.setdefault("omdb_syn", {})
    key = f"ep|{show}|{season}|{ep}"
    ent = store.get(key)
    if ent and time.time() - ent.get("t", 0) < OMDB_TTL_DAYS * 86400 and not _cut(ent.get("p", "")):
        return ent.get("p", ""), ent.get("n", "")
    lookup = EEL_SHOW_LOOKUP.get(show) or SYN_ALIAS.get(show, show)
    if re.search(r"\((19|20)\d\d\)", lookup):
        return "", ""        # year-disambiguated shows (DuckTales (1987)...): OMDb's title match
                             # can't take the year here, so leave them to TVmaze/TVDB
    clean = re.sub(r"\s*\([^)]*\)\s*", " ", lookup).strip() or lookup
    q = {"t": clean, "Season": season, "Episode": ep, "plot": "short"}   # no year: OMDb ignores/mis-reads it here
    j = _omdb_get(**q)
    if j is None:
        return "", ""                                 # no budget left: try again next run
    plot = (j.get("Plot") or "").strip() if j.get("Response") == "True" else ""
    name = (j.get("Title") or "").strip() if j.get("Response") == "True" else ""
    if plot == "N/A": plot = ""
    if name == "N/A": name = ""
    plot = _omdb_full(plot, j.get("imdbID", ""))
    store[key] = {"t": time.time(), "p": plot, "n": name}
    if plot: _omdb_stats["hits"] += 1
    return plot, name

def _show_overview(title, cache, prefer_omdb=False):
    if prefer_omdb and title not in FIXED_DESC:
        p = _omdb_plot(title, cache, "series")
        if p:
            return p
    return _show_overview_db(title, cache)

def _show_overview_db(title, cache):
    """SHOW-level synopsis: TMDB -> TVmaze -> TVDB, cached. (YYYY) in title disambiguates."""
    if title in FIXED_DESC:                    # fixed override (no metadata lookup)
        return FIXED_DESC[title]
    if title in cache["show_syn"] and cache["show_syn"][title] and not _looks_foreign(cache["show_syn"][title]):
        return cache["show_syn"][title]
    lookup = SYN_ALIAS.get(title, title)
    ym = re.search(r"\((19|20)\d\d\)", lookup)
    year = ym.group(0)[1:-1] if ym else None
    clean = re.sub(r"\s*\((19|20)\d\d\)\s*", " ", lookup).strip() or lookup
    ov = ""
    if TMDB_KEY:
        params = {"query": clean}
        if year: params["first_air_date_year"] = year
        data = _tmdb_get("/search/tv", **params) or {}
        for res in (data.get("results") or [])[:3]:
            if res.get("overview") and not _looks_foreign(res["overview"]): ov = res["overview"].strip(); break
    if not ov and ENABLE_TVMAZE:
        d = _tvmaze_get("/singlesearch/shows", q=clean)
        if isinstance(d, dict) and d.get("summary"):
            ov = _TAGS.sub("", d["summary"]).strip()
    if not ov and ENABLE_TVDB:
        tid = _resolve_tvdb_id(clean, cache)
        if tid:
            d = _tvdb_get(f"/series/{tid}") or {}
            ov = (d.get("overview") or "").strip()
    cache["show_syn"][title] = ov
    return ov

def load_weekly_schedule(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except Exception as e:
        print(f"WARNING: cannot read {path} ({e}) - skipping"); return None

def _overlay(rows, specials):
    """Lay date-specific airings over a day's grid rows: trim/drop what they cover."""
    if not specials:
        return rows
    out = []
    for r in rows:
        segs = [(r[0], r[1])]
        for sp in specials:
            nxt = []
            for a, b in segs:
                if sp[1] <= a or sp[0] >= b:
                    nxt.append((a, b)); continue
                if a < sp[0]: nxt.append((a, sp[0]))
                if sp[1] < b: nxt.append((sp[1], b))
            segs = nxt
        for a, b in segs:
            if b - a < 5:                        # drop slivers under 5 minutes
                continue
            if a >= 1440 and any(sp[1] >= 1440 for sp in specials):
                continue                         # day replaced to midnight: no grid tail past it
            out.append([a, b] + list(r[2:]))
    return sorted(out + [list(s) for s in specials], key=lambda r: r[0])

def build_weekly(ch_id, name, logo, sched, cache, end, start=None, tz=_central_to_utc, specials=None):
    """Expand a source-local weekly grid forward over [start, end), convert to
    UTC via tz() (DST-aware), attach show-level synopses.

    Schedule rows are [start_m, stop_m, title] or [start_m, stop_m, title, desc];
    a 4th element is an inline description override (used e.g. for the Boomerang
    hour-segments, which all share the title "Boomerang")."""
    tv = ET.Element("tv", {"generator-info-name": f"{ch_id}-epg-generator"})
    ch = ET.SubElement(tv, "channel", {"id": ch_id})
    ET.SubElement(ch, "display-name").text = name
    if logo: ET.SubElement(ch, "icon", {"src": logo})
    WD = ["Monday","Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"]
    n = got = 0
    day = start or WEEKLY_START
    while day < end:
        rows = _overlay(sched.get(WD[day.weekday()], []), (specials or {}).get(day.strftime("%Y-%m-%d")))
        for row in rows:
            start_m, stop_m, title = row[0], row[1], row[2]
            inline = row[3] if len(row) > 3 else None
            subt = row[4] if len(row) > 4 else None
            st = tz(day + timedelta(minutes=start_m))
            sp = tz(day + timedelta(minutes=stop_m))
            if inline is not None:
                desc = inline
                # one-off films on CCN/RetroBlast: prefer the IMDb plot when OMDb has it
                if ch_id in OMDB_CHANNELS and re.search(r"\((19|20)\d\d\)$", title) and not subt:
                    desc = _omdb_plot(title, cache, "movie") or inline
            else:
                desc = _show_overview(title, cache, prefer_omdb=ch_id in OMDB_CHANNELS)
            p = ET.SubElement(tv, "programme", {
                "start": st.strftime("%Y%m%d%H%M%S") + " +0000",
                "stop":  sp.strftime("%Y%m%d%H%M%S") + " +0000",
                "channel": ch_id})
            ET.SubElement(p, "title", {"lang": "en"}).text = title
            if subt:
                ET.SubElement(p, "sub-title", {"lang": "en"}).text = subt
            if desc:
                ET.SubElement(p, "desc", {"lang": "en"}).text = desc; got += 1
            n += 1
        day += timedelta(days=1)
    print(f"  programmes: {n}")
    if ch_id in OMDB_CHANNELS:
        print(f"  OMDb: {'key set' if OMDB_KEY else 'no OMDB_API_KEY - using TMDB/TVmaze/TVDB'}; "
              f"calls so far this run {_omdb_stats['calls']}, new IMDb plots {_omdb_stats['hits']}")
    if TMDB_KEY: print(f"  synopses attached: {got}")
    return tv

# ── Placid (webch.nl live weekly anime block) ──────────────────────────────
# Source serves only a short window, live ~once a week (Sat). We ROLLING-MERGE
# each run into placid_state.json (committed) so captured blocks persist, prune
# old history, then fill all off-air time with 12h filler. Output Placid.xml.
# Every schedule upload gets a NEW id. The bare endpoint lists them (newest first):
#   [{"id":44,"filename":"Oct 31.xml","uploaded_at":"2026-10-30 14:45:40"}, ...]
# so we read the list each run and pull the newest few uploads.
PLACID_LIST_URL     = "https://placid.webch.nl/assets/api/schedules.php"
PLACID_URL          = PLACID_LIST_URL + "?id={id}"
PLACID_FALLBACK_ID  = 44                      # used only if the list itself can't be read
PLACID_FETCH_LATEST = 4                       # how many of the newest uploads to pull each run
PLACID_OUTPUT       = "Placid.xml"
PLACID_ID           = "Placid"
PLACID_NAME         = "Placid"
PLACID_LOGO         = "https://i.imgur.com/0PCSYdW.png"
PLACID_STATE        = "placid_state.json"   # rolling store of real programmes seen (commit it)
PLACID_KEEP_DAYS    = 21                      # retain this much past history
PLACID_HORIZON_DAYS = 14                      # extend off-air filler this far ahead of now
PLACID_FILLER_TITLE = "PLACID IS OFFLINE FOR THE WEEK"
PLACID_FILLER_DESC  = ("Only the best in anime(tion)."
                       "\n\n"
                       "Placid is live every Saturday at 5:00 PM EST.")

def _xmltv_to_utc(ts):
    """'YYYYmmddHHMMSS ±HHMM' -> naive UTC datetime."""
    parts = (ts or "").split()
    d = parts[0]; off = parts[1] if len(parts) > 1 else "+0000"
    base = datetime.strptime(d, "%Y%m%d%H%M%S")
    sign = 1 if off[0] == "+" else -1
    return base - sign * timedelta(hours=int(off[1:3]), minutes=int(off[3:5]))

def _next_grid12(dt):
    """Next 00:00 or 12:00 UTC strictly after dt (12h filler grid)."""
    b = dt.replace(hour=0, minute=0, second=0, microsecond=0)
    for h in (0, 12, 24):
        c = b + timedelta(hours=h)
        if c > dt:
            return c
    return dt + timedelta(hours=12)

def fetch_placid_uploads():
    """Newest Placid schedule uploads as a list of XML roots, OLDEST first (so a newer
    upload overrides an older one where they overlap)."""
    ids = []
    try:
        r = requests.get(PLACID_LIST_URL, timeout=30, headers={"User-Agent": "Mozilla/5.0"})
        r.raise_for_status()
        rows = [x for x in r.json() if isinstance(x, dict) and str(x.get("id", "")).isdigit()]
        rows.sort(key=lambda x: (x.get("uploaded_at") or "", int(x["id"])))
        ids = [int(x["id"]) for x in rows][-PLACID_FETCH_LATEST:]
        print(f"  Placid uploads listed: {len(rows)}; using ids {ids} "
              f"(newest: {rows[-1].get('filename')} uploaded {rows[-1].get('uploaded_at')})" if rows else "  Placid: empty upload list")
    except Exception as e:
        print(f"WARNING: Placid upload list unreadable ({e}) - falling back to id {PLACID_FALLBACK_ID}")
    if not ids:
        ids = [PLACID_FALLBACK_ID]
    roots = []
    for i in ids:
        root = fetch_xml_safe(PLACID_URL.format(id=i), f"Placid id {i}")
        if root.findall("programme"):
            roots.append(root)
    return roots

def build_placid(src_roots, state_path=PLACID_STATE, now=None):
    now = now or datetime.utcnow()
    try:
        with open(state_path, encoding="utf-8") as f:
            state = json.load(f)
    except Exception:
        state = {}
    added = 0
    if not isinstance(src_roots, (list, tuple)):
        src_roots = [src_roots]
    for src_root in src_roots:                    # oldest upload first
        upl = [p for p in src_root.findall("programme") if p.get("start") and p.get("stop")]
        if not upl:
            continue
        # a newer upload REPLACES whatever we had inside its time span (handles reshuffles)
        a = min(_xmltv_to_utc(p.get("start")) for p in upl)
        b = max(_xmltv_to_utc(p.get("stop")) for p in upl)
        state = {k: v for k, v in state.items() if not (a <= _xmltv_to_utc(k) < b)}
        for prog in upl:
            np = ET.fromstring(ET.tostring(prog)); np.set("channel", PLACID_ID)
            _strip_local_images(np)
            key = np.get("start")
            if key not in state:
                added += 1
            state[key] = ET.tostring(np, encoding="unicode")        # add or refresh
    cutoff = now - timedelta(days=PLACID_KEEP_DAYS)
    state = {k: v for k, v in state.items() if _xmltv_to_utc(k) >= cutoff}
    with open(state_path, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=0, sort_keys=True)

    tv = ET.Element("tv", {"generator-info-name": "placid-epg-generator"})
    ch = ET.SubElement(tv, "channel", {"id": PLACID_ID})
    ET.SubElement(ch, "display-name").text = PLACID_NAME
    ET.SubElement(ch, "icon", {"src": PLACID_LOGO})

    reals = []
    for xmlstr in state.values():
        p = ET.fromstring(xmlstr)
        reals.append((_xmltv_to_utc(p.get("start")), _xmltv_to_utc(p.get("stop")), p))
    reals.sort(key=lambda r: r[0])

    span_start = min([r[0] for r in reals] + [now]) if reals else now
    span_end   = max([r[1] for r in reals] + [now + timedelta(days=PLACID_HORIZON_DAYS)])

    def add_filler(a, b):
        t = a
        while t < b:
            end = min(_next_grid12(t), b)
            fp = ET.SubElement(tv, "programme", {
                "start": t.strftime("%Y%m%d%H%M%S") + " +0000",
                "stop":  end.strftime("%Y%m%d%H%M%S") + " +0000",
                "channel": PLACID_ID})
            ET.SubElement(fp, "title", {"lang": "en"}).text = PLACID_FILLER_TITLE
            ET.SubElement(fp, "desc",  {"lang": "en"}).text = PLACID_FILLER_DESC
            t = end

    cursor = span_start
    for a, b, p in reals:
        if a > cursor:
            add_filler(cursor, a)
        tv.append(p)
        if b > cursor:
            cursor = b
    if cursor < span_end:
        add_filler(cursor, span_end)
    print(f"  Placid: {len(reals)} real programmes (+{added} new this run), filler to now+{PLACID_HORIZON_DAYS}d")
    return tv

# ── 40 Media Group (ENT + Totalmusic FAST channels) ─────────────────────────
# Each channel exposes a JSON guide at api.40mediagroup.com. Times are already
# ISO-8601 in UTC (…+00:00) so no tz conversion is needed (verified against the
# live on-air anchor). Titles/sub-titles/descriptions/categories are the feed's
# own Spanish-localized text, copied as-is. tvg-id == the JSON url slug.
# Rebuilt once per UTC day: the <tv date="YYYYMMDD"> stamp gates same-day reruns
# (the Whiplash workflow fires several times a day; this output only changes once).
MEDIA40_OUTPUT   = "40media.xml"
MEDIA40_URL      = "https://api.40mediagroup.com/xmltv/programacion/{slug}/guia.json"
MEDIA40_HEADERS  = {**BROWSER_HEADERS, "Accept": "application/json, text/plain, */*"}
# (tvg-id / url-slug, display-name, logo)
MEDIA40_CHANNELS = [
    ("entchannel",     "ENT Channel",      "https://i.imgur.com/5w7jlcr.png"),
    ("entclassic",     "ENT Classic",      "https://i.imgur.com/42wUAun.png"),
    ("entcomedy",      "ENT Comedy",       "https://i.imgur.com/22yAycO.png"),
    ("entdrama",       "ENT Drama",        "https://i.imgur.com/ARLD4hQ.png"),
    ("entextreme",     "ENT Extreme",      "https://i.imgur.com/AZwQU5n.png"),
    ("entfamily",      "ENT Family",       "https://i.imgur.com/ez5UE1a.png"),
    ("entlife",        "ENT Life",         "https://i.imgur.com/V6hdLT0.png"),
    ("entmovies",      "ENT Movies",       "https://i.imgur.com/wVcolSX.png"),
    ("totalmusic",     "Totalmusic",       "https://i.imgur.com/S9i0Vi4.png"),
    ("totalmusic-80s", "Totalmusic 80s",   "https://i.imgur.com/uG229hI.png"),
    ("totalmusic-00s", "Totalmusic 2000s", "https://i.imgur.com/JResjBY.png"),
]

def _iso_to_xmltv(s):
    """ISO-8601 (feed is already UTC, +00:00) -> 'YYYYmmddHHMMSS +0000'."""
    dt = datetime.fromisoformat(s)
    dt = dt.astimezone(timezone.utc) if dt.tzinfo else dt
    return dt.strftime("%Y%m%d%H%M%S") + " +0000"

def _trim_cut(text):
    """40 Media's feed cuts long descriptions mid-word ("...como un cazador, y...").
    Keep everything up to the last full sentence; with no full sentence, end on the
    last whole word with an ellipsis. Spanish text stays as it is (it's a Spanish channel)."""
    t = text.rstrip()
    if not t.endswith(("...", "\u2026")):
        return text
    body = t.rstrip(".\u2026").rstrip()
    m = list(re.finditer(r'[.!?][\"\u201d\u2019)]?(?=\s)', body))
    if m:
        return body[:m[-1].end()].strip()
    return re.sub(r"\s+\S*$", "", body).rstrip(" ,;:") + "\u2026"

def build_40media(now=None):
    """Scrape the 11 40 Media Group JSON guides into one XMLTV tree. Returns the
    tree, or None to leave the committed 40media.xml untouched (already built today,
    or every feed failed)."""
    now = now or datetime.utcnow()
    today = now.strftime("%Y%m%d")
    try:                                   # once-a-day gate
        if ET.parse(MEDIA40_OUTPUT).getroot().get("date") == today:
            print(f"  40media: already built today ({today}) - skipping")
            return None
    except Exception:
        pass

    tv = ET.Element("tv", {"generator-info-name": "40media-epg-generator", "date": today})
    for slug, name, logo in MEDIA40_CHANNELS:      # declare every channel up front
        ch = ET.SubElement(tv, "channel", {"id": slug})
        ET.SubElement(ch, "display-name").text = name
        if logo:
            ET.SubElement(ch, "icon", {"src": logo})

    ok = total = 0
    for slug, name, logo in MEDIA40_CHANNELS:
        try:
            r = requests.get(MEDIA40_URL.format(slug=slug), headers=MEDIA40_HEADERS, timeout=30)
            r.raise_for_status()
            progs = (r.json() or {}).get("programmes") or []
        except Exception as e:
            print(f"  40media {slug}: fetch failed ({e}) - channel left empty this run")
            continue
        n = 0
        for pr in progs:
            try:
                st, sp = _iso_to_xmltv(pr["start"]), _iso_to_xmltv(pr["stop"])
            except Exception:
                continue
            p = ET.SubElement(tv, "programme", {"start": st, "stop": sp, "channel": slug})
            ET.SubElement(p, "title", {"lang": "es"}).text = (pr.get("title") or "").strip() or name
            for src, tag in (("subtitle", "sub-title"), ("desc", "desc"), ("category", "category")):
                val = (pr.get(src) or "").strip()
                if src == "desc":
                    val = _trim_cut(val)
                if val:
                    ET.SubElement(p, tag, {"lang": "es"}).text = val
            icon = (pr.get("icon") or "").strip()
            if icon:
                ET.SubElement(p, "icon", {"src": icon})
            n += 1
        ok += 1; total += n
        print(f"  40media {slug}: {n} programmes")
    if ok == 0:
        print("  40media: ALL feeds failed - keeping existing 40media.xml unchanged")
        return None
    print(f"  40media: {ok}/{len(MEDIA40_CHANNELS)} channels, {total} programmes")
    return tv

# ── Locomotion (fan-revived Latin American anime channel) ────────────────────
# Source: the channel's own XMLTV guide. It went stale in Jan 2026 (3 identical
# days), but the channel still plays that same 24h schedule every day - verified
# Oct 25 2026 on air (Duckman, then South Park on the half hour). Its wall-clock
# times are re-read at LOCO_UTC_OFFSET_H: the stream ran at UTC-5 on Oct 25, then
# moved to UTC-4 (= the file's own -0400) by Nov 2 2026 - verified on air (Los
# Cazadores de Duendes after Evangelion). If the feed ever covers "now" again, its
# real dates are used (same offset); otherwise its latest full day is looped forward.
LOCO_URL          = "http://epg.locomotiontv.com/guia.xml"
LOCO_OUTPUT       = "Locomotion.xml"
LOCO_ID           = "Locomotion"
LOCO_NAME         = "Locomotion"
LOCO_LOGO         = "https://i.imgur.com/g5psxlY.png"
LOCO_SRC_CHANNEL  = "Locomotion"
LOCO_UTC_OFFSET_H = -4        # channel's real clock (UTC-4 since Nov 2026); change if it drifts an hour
LOCO_DAYS         = 14        # loop this many days ahead

def _loco_wallclock(ts):
    """'YYYYmmddHHMMSS ±HHMM' -> naive wall-clock datetime (offset ignored on purpose)."""
    return datetime.strptime((ts or "").split()[0], "%Y%m%d%H%M%S")

def build_locomotion(src_root, now=None):
    now = now or datetime.utcnow()
    progs = [p for p in src_root.findall("programme") if p.get("channel") == LOCO_SRC_CHANNEL]
    if not progs:
        return None                                   # fetch failed: keep last file
    off = timedelta(hours=LOCO_UTC_OFFSET_H)
    def utc(wall): return wall - off                  # wall-clock at UTC-5 -> UTC
    items = []
    for p in progs:
        try:
            a, b = _loco_wallclock(p.get("start")), _loco_wallclock(p.get("stop"))
        except ValueError:
            continue
        if b > a:
            items.append((a, b, p))
    items.sort(key=lambda x: x[0])
    tv = ET.Element("tv", {"generator-info-name": "locomotion-epg-generator"})
    ch = ET.SubElement(tv, "channel", {"id": LOCO_ID})
    ET.SubElement(ch, "display-name").text = LOCO_NAME
    ET.SubElement(ch, "icon", {"src": LOCO_LOGO})

    def emit(start_utc, stop_utc, p):
        np_ = ET.SubElement(tv, "programme", {
            "start": start_utc.strftime("%Y%m%d%H%M%S") + " +0000",
            "stop":  stop_utc.strftime("%Y%m%d%H%M%S") + " +0000",
            "channel": LOCO_ID})
        for child in p:
            if child.tag in ("title", "sub-title", "desc", "date", "category", "icon", "episode-num"):
                np_.append(ET.fromstring(ET.tostring(child)))

    if items and utc(items[-1][1]) > now + timedelta(hours=24):
        for a, b, p in items:                          # feed is current: use its dates
            emit(utc(a), utc(b), p)
        print(f"  Locomotion: live guide is current - {len(items)} programmes")
        return tv

    # stale: take the latest complete day and repeat it daily
    last_day = items[-1][0].date()
    day = [(a, b, p) for a, b, p in items if a.date() == last_day]
    if sum((b - a).total_seconds() for a, b, _ in day) < 20 * 3600:   # partial last day
        prev = last_day - timedelta(days=1)
        day = [(a, b, p) for a, b, p in items if a.date() == prev] or day
    base = day[0][0].replace(hour=0, minute=0, second=0)
    template = [(a - base, b - base, p) for a, b, p in day]
    first = (now + off).replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=1)
    n = 0
    for d in range(LOCO_DAYS + 1):
        day0 = first + timedelta(days=d)
        for sa, sb, p in template:
            emit(utc(day0 + sa), utc(day0 + sb), p); n += 1
    print(f"  Locomotion: guide is stale (last day {last_day}) - looped its "
          f"{len(template)}-slot day for {LOCO_DAYS + 1} days at UTC{LOCO_UTC_OFFSET_H:+d} ({n} programmes)")
    return tv

def build_m3u():
    lines = [f'#EXTM3U url-tvg="{EPG_RAW_URL}"', ""]
    disp = {v[0]: v[1] for v in WL_CHANNEL_MAP.values()}
    for local_id in WL_M3U_ORDER:
        lines.append(
            f'#EXTINF:-1 group-title="whiplash" tvg-id="{local_id}" '
            f'tvg-logo="{WL_LOGOS[local_id]}",{disp[local_id]}')
        lines.append(WL_STREAMS[local_id])
    return "\n".join(lines) + "\n"

def indent(elem, level=0):
    i = "\n" + level * "  "
    if len(elem):
        if not elem.text or not elem.text.strip(): elem.text = i + "  "
        for child in elem:
            indent(child, level + 1)
            if not child.tail or not child.tail.strip(): child.tail = i + "  "
        if not elem[-1].tail or not elem[-1].tail.strip(): elem[-1].tail = i
    else:
        if level and (not elem.tail or not elem.tail.strip()): elem.tail = i

EPG_OUTPUT = "Whiplash.xml"          # renamed from epg.xml (same tvg-ids)
M3U_OUTPUT = "playlist.m3u"
EPG_RAW_URL = "https://raw.githubusercontent.com/s-digweed/Whiplash/main/Whiplash.xml"

# ── Webchnl dummies (webchnldummies.xml) ──────────────────────────────────────
# Guide for the Webchnl playlist's dummy channels: the "##### GROUP #####" separators
# that head each group in TiviMate (guide row just repeats the name) plus simple
# filler channels like Aurora. tvg-id here = tvg-id in webchnl.m3u.
DUMMIES_OUTPUT = "webchnldummies.xml"
SEPARATORS = [
    ("SEP.Webchnl",   "##### WEBCHNL #####",       "https://i.imgur.com/SGcDJuQ.png"),
    ("SEP.Vueue",     "##### VUEUE #####",         "https://i.imgur.com/EPyPPzh.png"),
    ("SEP.RetroTV",   "##### RETRO TV #####",      "https://i.imgur.com/LT3nBqW.png"),
    ("SEP.MistLive",  "##### MIST LIVE #####",     "https://i.imgur.com/vZhDOlD.png"),
    ("SEP.40Media",   "##### 40MEDIA GROUP #####", "https://i.imgur.com/Q9lOrSk.png"),
    ("SEP.Others",    "##### OTHERS #######",      "https://i.imgur.com/6UZEDRL.png"),
    ("SEP.Kift",      "##### KIFT #####",          "https://i.imgur.com/TZQU11E.png"),
    ("SEP.USWebchnl", "##### US - WEBCHNL #####",  "https://i.imgur.com/SGcDJuQ.png",
     "##### US - WEBCHNL #####"),               # optional 4th field = description
]
# (tvg-id, display name, logo, title, description, block hours)
DUMMY_CHANNELS = [
    ("Aurora", "Aurora", "https://i.imgur.com/KHHOX8e.png", "Aurora",
     "Aurora is a family channel broadcasting cartoons, anime and live-action films every weekend.", 12),
    ("flashBAK", "flashBAK", "https://i.imgur.com/AWzw5cX.png", "flashBAK",
     "Take a break from the modern world. Come say hello again to the shows, movies, and songs that defined your childhood.", 12),
    ("TLPlus", "TL+", "https://i.imgur.com/TbL9E10.png", "TL+",
     "Somos un canal de Televisión online de origen salvadoreño con programación de contenido anime para toda América Latina.", 12),
    ("Magical", "Magical", "https://i.imgur.com/NhU22Zs.png", "Magical",
     "Magical celebrates several anime genres from magical girl to idol culture.", 12),
    ("OptiradioTV", "Optiradio TV", "https://i.imgur.com/7BSz9wO.png", "Optiradio TV",
     "Optiradio TV", 12),
    ("DIJIT", "DIJIT", "https://i.imgur.com/7h0QRo9.png", "DIJIT / Joy.Rebel",
     "Accept no imitation.", 12),
    ("Dotwave", "Dotwave", "https://i.imgur.com/GpmmAxf.png", "Dotwave",
     "Canada's spot for comedy. From sitcoms like Fresh Prince to reality comedies like Kenny vs. Spenny.\n\nWe're comedy on the dot.", 12),
    ("NICAPlus", "NICA+", "https://i.imgur.com/05LqN3Q.png", "NICA+",
     "El primer canal online en Nicaragua trayendo la mejor programación Geek hacia los chavalos nicaragüenses con un gran orgullo pinolero.", 12),
    ("JNIME", "JNIME", "https://i.imgur.com/kVC9ASD.png", "JNIME",
     "it feels right at home.", 12),
    ("WYLP", "WYLP", "https://i.imgur.com/yzydOWR.png", "WYLP 5",
     "WYLP, also known as Channel 5, is an independent low-power analog television station in York, Pennsylvania.\n\nThe station primarily broadcasts sitcoms from the 1980s and 1990s, cartoons and movies, in the structure of a mid-to-late 90s independent TV station.", 12),
    ("OTVN", "OTVN", "https://i.imgur.com/Tx28h4X.png", "OTVN",
     "When the other toon channels weren't enough for some reason, you find yourself buried so deep in video tapes that you'd have to get someone to do some shoveling to get you out.", 12),
    ("CrossRift", "CrossRift", "https://i.imgur.com/bLuLNHs.png", "CROSSRIFT IS OFFLINE. PLEASE STAND BY.",
     "CrossRift is an animation channel all about serving obscure cartoons by day and obscure anime by night. "
     "Comes with morning video game music through V.G.R (Video Game Radio) and nightly live action programming "
     "through Terra.\n\nSurfing through the Obscure.", 12),
    ("TelePosadas", "Tele Posadas", "https://i.imgur.com/XJD65oi.png", "Tele Posadas",
     "Entretenimiento y películas en vivo desde Posadas, Misiones.", 12),
    ("ObjectCentral", "Object Central", "https://i.imgur.com/Sm3bF3R.png", "Object Central",
     "A TV Channel for the osc!", 12),
    ("Telepix", "Telepix", "https://i.imgur.com/6CXVNAC.png", "Telepix",
     "Offering popular movies and shows you won't find anywhere else, Telepix is your Movie Hub.", 12),
    ("Collective", "Collective", "https://i.imgur.com/pMdLPNI.png", "Collective",
     "Tune in every day for the best dance tunes and chart topping hits.", 12),
    ("HubNetwork", "Hub Network", "https://i.imgur.com/HH5Dj6q.png", "Hub Network",
     "Hub Network", 12),
    ("NFKTV", "NFKTV", "https://i.imgur.com/GFMGxJ4.png", "NFKTV: Not your childhood network",
     "NFKTV (not for kids) is a mature channel that focuses on adult animation.", 12),
    ("Zip", ">zip.", "https://i.imgur.com/p43LXLK.png", ">zip.",
     ">zip. is an entertainment television station launched in 2022.", 12),
    ("Ultra", "ULTRA!", "https://i.imgur.com/KRPDEKf.png", "ULTRA!",
     "ITS ALL HERE FOR YA!", 12),
    ("Vortex2", "VORTEX2", "https://i.imgur.com/g1zjy2R.png", "VORTEX2",
     "VORTEX2", 12),
    ("AfterSwim", "[after swim]", "https://i.imgur.com/eMyNV35.png", "[after swim]",
     "[after swim]", 12),
    ("NNRetro", "Nicktoons Network Retro", "https://i.imgur.com/rFfQmKL.png", "Nicktoons Network Retro",
     "Nicktoons Network Retro", 12),
    ("WhiplashFM", "Whiplash FM", "https://i.imgur.com/aBjYjZz.png", "Whiplash FM",
     "Nothing but beats.", 12),
    ("SwimRewind", "Swim Rewind", "https://i.imgur.com/WwOUcmM.png", "Swim Rewind",
     "THIS STREAM IS OFFLINE.", 12),
    ("CNExtras", "CN Extras", "https://i.imgur.com/sCOrQv4.png", "CN Extras",
     "CNEX is a webchannel based on the CHECK it 3.0 era and Toonami's 2014 era. All your favorite programming from 2013-2015, brought in an era-accurate package. With custom GIFs and Promotional Material, we make sure to bring back your nostalgia!", 12),
    ("ThrowbackTube", "ThrowbackTube", "https://i.imgur.com/DId341p.png", "ThrowbackTube",
     "ThrowbackTube", 12),
    ("RetroNick", "RetroNick", "https://i.imgur.com/Tx9YMlJ.png", "RetroNick",
     "RetroNick", 12),
    ("EnerGeek", "EnerGeek", "https://i.imgur.com/clbbkA3.png", "EnerGeek",
     "El canal insignia de la familia EnerGeek te transporta a través de un viaje nostálgico con una cuidadosa selección de series y películas icónicas de las décadas de los 80, 90 y 2000. Además, ofrece un contenido original producido por su talentoso equipo, garantizando una experiencia única. Prepárate para sumergirte en una emocionante programación que te hará revivir momentos inolvidables y despertarán una nostalgia inigualable.", 12),
    ("EnerGeekRadio", "EnerGeek Radio", "https://i.imgur.com/2PQ1wFT.png", "EnerGeek Radio",
     "Canal parte de la familia EnerGeek, donde podrás explorar un poco de la cultura chilena mientras te deleitas con las mejores melodías de K-Pop, J-Pop y J-Rock. Además, no te pierdas la oportunidad de disfrutar de la producción de algunos de nuestros programas originales. ¡Una experiencia única que combina lo mejor de la música y la diversidad cultural!", 12),
    ("EnerGeekFan", "EnerGeek Fan", "https://i.imgur.com/spdqBo8.png", "EnerGeek Fan",
     "Este canal, parte de la familia EnerGeek, ofrece una programación diversa las 24 horas del día. Desde emocionantes caricaturas hasta cautivadoras series de animación japonesa, pasando por vibrantes series live-action y divertidas sitcoms, es el destino perfecto para todos los amantes del entretenimiento.", 12),
]
DUMMY_DAYS = 14

def build_dummies():
    tv = ET.Element("tv", {"generator-info-name": "webchnl-dummies"})
    day0 = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=1)
    rows = [(sep[0], sep[1], sep[2], sep[1], (sep[3] if len(sep) > 3 else None), 24)
            for sep in SEPARATORS] + DUMMY_CHANNELS
    for cid, name, logo, *_ in rows:
        ch = ET.SubElement(tv, "channel", {"id": cid})
        ET.SubElement(ch, "display-name").text = name
        if logo:
            ET.SubElement(ch, "icon", {"src": logo})
    for cid, _, _, title, desc, hours in rows:
        t, end = day0, day0 + timedelta(days=DUMMY_DAYS + 1)
        while t < end:
            pr = ET.SubElement(tv, "programme", {"start": t.strftime("%Y%m%d%H%M%S +0000"),
                                                 "stop": (t + timedelta(hours=hours)).strftime("%Y%m%d%H%M%S +0000"),
                                                 "channel": cid})
            ET.SubElement(pr, "title", {"lang": "en"}).text = title
            if desc:
                ET.SubElement(pr, "desc", {"lang": "en"}).text = desc
            t += timedelta(hours=hours)
    return tv

def build_all(wl_root, eel_root, cache):
    tv = ET.Element("tv", {"generator-info-name": "whiplash-eel-epg-generator"})
    add_channels(tv, WL_CHANNEL_MAP, WL_LOGOS)
    add_channels(tv, EEL_CHANNEL_MAP, EEL_LOGOS)
    print("Whiplash:"); copy_whiplash(tv, wl_root, cache)
    print("Eel:");      build_eel(tv, eel_root, cache)
    return tv


_WL_COPIED = {loc for loc, _ in WL_CHANNEL_MAP.values()}   # whiplash.cc channels: their text is kept as-is

_RANGE_END = (r"(?:\d(?:\s?[AaPp]\.?[Mm]\.?)?|\b[A-Z]"
              r"|\b(?:Mon|Tues?|Wed(?:nes)?|Thu(?:rs)?|Fri|Sat(?:ur)?|Sun)(?:day)?"
              r"|\b(?:Jan|Feb|Mar|Apr|May|June?|July?|Aug|Sept?|Oct|Nov|Dec)[a-z]*)")

def _em_dash(text):
    """House rule for descriptions: a spaced " - " or " – " becomes a spaced em dash " — ".
    A range ("A to B") keeps a plain spaced hyphen: times and numbers ("6:00 a.m. - 9:30 a.m.",
    "1998 - 2001"), single letters ("A - B"), days ("Monday - Friday") and months ("June - August").
    Sketch lists ("Sketches include ...", In Living Color) are left alone: the hyphen is in a sketch name."""
    def _swap(m):
        left, right = text[:m.start()], text[m.end():]
        if re.search(_RANGE_END + r"\.?$", left) and re.match(_RANGE_END + r"(?![a-z])|\d", right):
            return " - "                               # a range: plain hyphen (an en dash becomes one too)
        if re.search(r"\bSaga$", left) and re.match(r"(?:[A-Z][\w'’.]*\s+){1,4}Saga\b", right):
            return " - "                               # saga span: "Saiyan Saga - Namek Saga"
        return " — "
    text = re.sub(r"\s*-{2,3}\s*", " \u2014 ", text).strip()   # OMDb/TMDB "--" (any spacing) -> " — ", always
    if re.match(r"\s*(?:sketches|segments|skits)\b", text, re.I):
        return text                                    # sketch lists: " - " belongs to a sketch's name
    return re.sub(r"\s+[-–]\s+", _swap, text)

def _tidy_text(t):
    """OMDb/TMDB/IMDb clean-up, every Whiplash-repo channel: HTML entities ("&#39;"), mojibake
    ("â€¦" -> "…"), doubled quotes (""true love"" -> "true love") and "--" (any spacing) -> " — "."""
    if "&" in t and re.search(r"&(?:#\d+|#x[0-9a-f]+|[a-z]+);", t, re.I):
        t = html.unescape(t)
    if re.search(r"â€|Ã[\x80-\xbf]|Â[\xa0-\xbf]", t):
        try: t = t.encode("cp1252").decode("utf-8")
        except (UnicodeEncodeError, UnicodeDecodeError): pass
    t = re.sub(r'"{2,}', '"', t)
    # source credits like 'From TV Guide: "..."' (TMDB/IMDb copy-paste): drop the credit and the wrapping quotes
    m = re.match(r'(?i)\s*(?:from|via|source:?|according to)\s+(?:the\s+)?(?:tv\s*guide|tv\.com|imdb|tmdb|'
                 r'wikipedia|tvmaze|thetvdb|tvdb|netflix|hulu|amazon|press release)\s*[:\-\u2014,]\s*', t)
    if m:
        t = t[m.end():].strip()
        if t.count('"') == 2 and t.startswith('"') and re.search(r'"\W*$', t):
            t = re.sub(r'"(\W*)$', r"\1", t[1:])
    t = re.sub(r"[ \t]{2,}", " ", t)                     # double spaces after sentences
    t = re.sub(r"\s*-{2,3}\s*", " \u2014 ", t)
    return re.sub(r"[ \t]*\u2014[ \t]*", " \u2014 ", t).strip()     # house style: spaced em dash " — "

_DANGLING = re.compile(r"(?i)\b(?:it|the|a|an|to|of|and|or|but|in|on|at|for|with|that|really|is|was|"
                       r"his|her|their|its|as|by|from|who|which|when|so|very)$")

_SCRUB_CACHE = None          # the description cache, handed to _scrub by main()

def _complete_cut(prog, t):
    """A copied description that stops with "..." or mid-sentence: look for the full text on TMDB,
    then OMDb (IMDb). It's only replaced when the found text starts with the same words, so a
    deliberate teaser ("...") that differs from TMDB/IMDb is left alone. Returns the full text or None."""
    if _SCRUB_CACHE is None:
        return None
    title = (prog.findtext("title") or "").strip()
    on = prog.find("episode-num[@system='onscreen']")
    m = re.match(r"S(\d+)\s*E(\d+)", (on.text or "") if on is not None else "")
    norm = lambda x: re.sub(r"[^a-z0-9]+", " ", (x or "").lower()).strip()
    stem = norm(re.sub(r"(\.\.\.|\u2026)\s*$", "", t))
    stem = stem.rsplit(" ", 1)[0] if " " in stem else stem       # the last word may itself be cut
    if len(stem) < 25:
        return None
    cands = []
    try:
        if m:
            s_, e_ = int(m.group(1)), int(m.group(2))
            cands.append(_tmdb_meta(title, s_, e_, _SCRUB_CACHE)[0])
            cands.append(_omdb_episode(title, s_, e_, _SCRUB_CACHE)[0])
        elif _YEAR_IN_TITLE.search(title):
            cands.append(_movie_meta(title, _SCRUB_CACHE)[1])
            cands.append(_omdb_plot(re.sub(r"\s*\((?:19|20)\d\d\)$", "", title), _SCRUB_CACHE, "movie"))
    except Exception:
        return None
    for c in cands:
        c = (c or "").strip()
        if c and not _cut(c) and len(norm(c)) > len(stem) and norm(c).startswith(stem):
            return c
    return None

def _looks_cut(t):
    """True when a source description stops mid-sentence ("... the mantle is plastic. It")."""
    t = (t or "").rstrip()
    return bool(t) and not re.search(r"[.!?…:;\"'”’)\]]$", t) and bool(_DANGLING.search(t))

def _end_punct(t):
    """House rule: a description ends with punctuation. A sentence the source cut off mid-way
    ("... Scientists often say that the mantle is plastic. It") loses its broken tail; anything
    else (a list, a complete thought) just gets a closing period."""
    t = t.rstrip()
    if not t or re.search(r"[.!?…:;\"'”’)\]]$", t):
        return t
    last = t.rfind("\n")
    if re.match(r"(?i)(?:guest appearances?|theme song performers?):", t[last + 1:]):
        return t                                               # credit line (Squidbillies), not a sentence
    para = t[last + 1:]
    m = list(re.finditer(r"[.!?…][\"'”’)]*\s+(?=[A-Z])", para))
    cut_word = _looks_cut(t)                                   # every source stopped mid-sentence
    if m and cut_word and not re.search(r"(?i)^(?:games|sketches|segments)", para):
        return t[:last + 1] + para[:m[-1].end()].rstrip()
    return t + "."

# Official Lupin names, on every channel (lookups keep the database spellings, so this is display only):
# the 1971 series "Lupin III", the 1977 series "Lupin the Third: Part II", films "Lupin III: Film (Year)".
LUPIN_DISPLAY = {
    "Lupin the Third": "Lupin III", "Lupin The Third": "Lupin III",
    "Lupin the 3rd": "Lupin III", "Lupin The 3rd": "Lupin III",
    "Lupin the Third Part II": "Lupin the Third: Part II", "Lupin The Third Part II": "Lupin the Third: Part II",
    "Lupin the Third Part 2": "Lupin the Third: Part II", "Lupin the 3rd Part II": "Lupin the Third: Part II",
    "Lupin The 3rd Part II": "Lupin the Third: Part II",
}
_LUPIN_FILM = re.compile(r"^Lupin (?:the|The) (?:Third|3rd)\s*[:\-]\s*(?!Part\b)(.+\((?:19|20)\d\d\))$")

def _lupin_display(t):
    t = (t or "").strip()
    if t in LUPIN_DISPLAY:
        return LUPIN_DISPLAY[t]
    m = _LUPIN_FILM.match(t)
    return f"Lupin III: {m.group(1)}" if m else None

_PART_PAREN = re.compile(r"\s*\((?:Part\s*)?(\d{1,2})\)(?=\s*(?:/|$))", re.I)
_DOUBLE_PART = re.compile(r"^(?P<n>.+?): Part (?P<a>\d+) / (?P=n): Part (?P<b>\d+)$")

# whiplash.cc shows with no episode titles: their "Episode N" sub-title only repeats the S/E, so it goes
# (only while the programme has an S/E). Taqi-confirmed shows only.
WL_NO_EP_TITLES = {"Gogglebox", "Mel Giedroyc: Unforgivable"}

def _wl_parts(prog):
    """whiplash.cc channels: "Pete (1) / Pete (2)" -> "Pete: Part 1 / Pete: Part 2" (house rule ": Part N",
    segments always " / "), and a same-name consecutive double gets a ranged S/E: S08 E06-07."""
    s_el = prog.find("sub-title")
    if s_el is None or not s_el.text:
        return
    if ((prog.findtext("title") or "").strip() in WL_NO_EP_TITLES
            and re.fullmatch(r"\s*Episode\s*\d+\s*", s_el.text)
            and any(en.get("system") == "onscreen" for en in prog.findall("episode-num"))):
        prog.remove(s_el)
        return
    sub = re.sub(r"\s+/\s*|\s*/\s+", " / ", s_el.text.strip())   # " /", "/ " -> " / " (never "24/7", "AC/DC")
    sub = _PART_PAREN.sub(lambda m: f": Part {m.group(1)}", sub)
    s_el.text = sub
    m = _DOUBLE_PART.match(sub)
    if not m or int(m.group("b")) != int(m.group("a")) + 1:
        return
    for en in prog.findall("episode-num"):
        if en.get("system") == "onscreen":
            mm = re.match(r"^(S\d+ )E(\d+)$", (en.text or "").strip())
            if mm:
                e = int(mm.group(2))
                en.text = f"{mm.group(1)}E{e:02d}-{e + 1:02d}"

def _scrub(root):
    """Safety net before any guide is written: drop U+FFFD (garbled characters crash IPTVBoss),
    and set em dashes in descriptions on every channel except the ones copied from whiplash.cc."""
    for t in root.iter("title"):                       # official Lupin names, every channel
        new = _lupin_display(t.text)
        if new:
            t.text = new
    for t in root.iter("title"):                       # never two years in one title, on any channel
        if t.text and (len(_YEAR_IN_TITLE.findall(t.text)) > 1
                       or re.search(r"\b((?:19|20)\d\d)\s*\(\s*\1\s*\)", t.text)):
            fixed = _one_year(t.text)
            print(f"  WARNING: double year fixed: {t.text!r} -> {fixed!r}")
            t.text = fixed
    for prog in root.iter("programme"):
        # A <date> next to a title that already carries "(Year)": TiviMate prints the date after the title,
        # so "The Shining (1980)" + <date>1980</date> showed as "The Shining (1980) (1980)". The title keeps
        # the year (house rule), the <date> goes.
        if _YEAR_IN_TITLE.search(prog.findtext("title") or ""):
            for dt in list(prog.findall("date")):
                prog.remove(dt)
        for en in list(prog.findall("episode-num")):   # season 0 written as "-1.x.": invalid, players choke
            if en.get("system") == "xmltv_ns" and (en.text or "").strip().startswith("-"):
                prog.remove(en)
        if prog.get("channel") in _WL_COPIED:          # copied as-is, except "--" -> " — " and a closing full stop
            _wl_parts(prog)
            for d in prog.findall("desc"):
                if not d.text:
                    continue
                t = _tidy_text(d.text).rstrip()
                if _looks_cut(t) or _cut(t):           # never trimmed: completed from TMDB/OMDb, else logged
                    full = _complete_cut(prog, t)
                    if full:
                        print(f"  cut-off description completed ({prog.get('channel')}): {prog.findtext('title')!r}")
                        t = _em_dash(_tidy_text(full)).rstrip()
                        if t and t[-1].isalnum():
                            t += "."
                    else:
                        print(f"  WARNING: cut-off description ({prog.get('channel')}): "
                              f"{prog.findtext('title')!r} / {prog.findtext('sub-title') or ''!r}: ...{t[-60:]!r}"
                              " - no matching full text on TMDB/OMDb (may be a deliberate teaser)")
                elif t and t[-1].isalnum():
                    t += "."
                d.text = t
            continue
        keep_hyphen = (prog.findtext("title") or "").strip() in (SKETCH_SPLIT | STUNT_LIST)
        for d in prog.findall("desc"):                 # sketch/stunt lists keep their " - " (house rule)
            if d.text: d.text = _end_punct(_tidy_text(d.text) if keep_hyphen else _em_dash(_tidy_text(d.text)))
    _byc = {}
    for prog in root.iter("programme"):
        _byc.setdefault(prog.get("channel"), []).append(prog)
    for prog_list in _byc.values():                    # Window TV's off-air card runs up to the next programme
        prog_list.sort(key=lambda p: p.get("start", ""))
        for a, b in zip(prog_list, prog_list[1:]):
            if (a.findtext("title") or "").startswith("Programmes Start at"):
                try:
                    gap = (datetime.strptime(b.get("start")[:14], "%Y%m%d%H%M%S")
                           - datetime.strptime(a.get("stop")[:14], "%Y%m%d%H%M%S")).total_seconds()
                except (TypeError, ValueError):
                    continue
                if 0 < gap <= 15 * 60:
                    a.set("stop", b.get("start"))
    for el in root.iter():
        if el.text and "\ufffd" in el.text: el.text = el.text.replace("\ufffd", "")
        if el.tail and "\ufffd" in el.tail: el.tail = el.tail.replace("\ufffd", "")
        for k, v in list(el.attrib.items()):
            if "\ufffd" in v: el.set(k, v.replace("\ufffd", ""))
    return root

def main():
    global _SCRUB_CACHE
    cache = load_desc_cache()
    _SCRUB_CACHE = cache
    if not TMDB_KEY:
        print("NOTE: TMDB_API_KEY not set - descriptions skipped this run.")
    print(f"Fetching {WL_URL} ...");  wl_root  = fetch_xml_safe(WL_URL, "Whiplash")
    print(f"Fetching {EEL_URL} ..."); eel_root = fetch_xml_safe(EEL_URL, "Eel")
    tv = build_all(wl_root, eel_root, cache)
    carried = _carry_over_empty(tv, EPG_OUTPUT)
    if carried:
        print(f"WARNING: empty this run, kept from the last guide: {', '.join(carried)}")
    if tv.find("programme") is None:
        print(f"ERROR: no programmes at all - keeping the previous {EPG_OUTPUT}, not overwriting it")
    else:
        indent(tv)
        ET.ElementTree(_scrub(tv)).write(EPG_OUTPUT, encoding="UTF-8", xml_declaration=True)
    with open(M3U_OUTPUT, "w", encoding="utf-8") as f: f.write(build_m3u())
    print(f"Wrote {EPG_OUTPUT} and {M3U_OUTPUT}")
    print(f"Channels: {len(tv.findall('channel'))}, programmes: {len(tv.findall('programme'))}")

    print(f"Fetching {MIST_URL} ...")
    mist_root = fetch_mist(MIST_URL)
    if mist_root.findall("channel") or mist_root.findall("programme"):
        print("MistLive:"); mtv = build_mist(mist_root, cache)
        indent(mtv)
        ET.ElementTree(_scrub(mtv)).write(MIST_OUTPUT, encoding="UTF-8", xml_declaration=True)
        print(f"Wrote {MIST_OUTPUT}")
        print(f"Channels: {len(mtv.findall('channel'))}, programmes: {len(mtv.findall('programme'))}")
    else:
        print(f"MistLive feed empty/unavailable - keeping existing {MIST_OUTPUT} unchanged")

    ccn_s, ccn_e   = _rolling(CCN_DAYS)
    nick_s, nick_e = _rolling(NICK_DAYS)
    tsd_s, tsd_e   = _rolling(TSD_DAYS)
    rb_s, rb_e     = _rolling(RB_DAYS, "America/New_York")
    # CCN: prefer the live site lineup; keep ccn_schedule.json in step as the fallback
    ccn_live = fetch_ccn_live()
    if ccn_live:
        try:
            old = load_weekly_schedule(CCN_SCHED_FILE) or {}
        except Exception:
            old = {}
        changed = sum(1 for d in ccn_live for row in ccn_live[d] if row not in (old.get(d) or []))
        if changed:
            with open(CCN_SCHED_FILE, "w", encoding="utf-8") as f:
                json.dump(ccn_live, f, ensure_ascii=False, indent=1)
            print(f"  CCN live: lineup CHANGED on the site ({changed} programme slots) - ccn_schedule.json updated")
        else:
            print("  CCN live: lineup read from the site, no change")
        unmapped = sorted({t for d in ccn_live for _, _, t in ccn_live[d]} - {t for d in old for _, _, t in old[d]})
        if unmapped:
            print("  CCN live: new titles (add to CCN_RENAMES if they need a cleaner name): " + "; ".join(unmapped))
    for out, cid, nm, logo, sfile, end, start, tz in (
        (CCN_OUTPUT,  CCN_ID,  CCN_NAME,  CCN_LOGO,  CCN_SCHED_FILE,  ccn_e,  ccn_s,  _central_to_utc),
        (NICK_OUTPUT, NICK_ID, NICK_NAME, NICK_LOGO, NICK_SCHED_FILE, nick_e, nick_s, _central_to_utc),
        (TSD_OUTPUT,  TSD_ID,  TSD_NAME,  TSD_LOGO,  TSD_SCHED_FILE,  tsd_e,  tsd_s,  _central_to_utc),
        (RB_OUTPUT,   RB_ID,   RB_NAME,   RB_LOGO,   RB_SCHED_FILE,   rb_e,   rb_s,   _eastern_to_utc)):
        sched = load_weekly_schedule(sfile)
        if not sched:
            continue
        print(f"{nm}:"); wtv = build_weekly(cid, nm, logo, sched, cache, end, start, tz,
                                            specials={RB_ID: RB_SPECIALS, NICK_ID: NICK_SPECIALS,
                                                      TSD_ID: TSD_SPECIALS}.get(cid))
        indent(wtv)
        ET.ElementTree(_scrub(wtv)).write(out, encoding="UTF-8", xml_declaration=True)
        print(f"Wrote {out}")
        print(f"Channels: {len(wtv.findall('channel'))}, programmes: {len(wtv.findall('programme'))}")

    print(f"Fetching Placid uploads from {PLACID_LIST_URL} ...")
    placid_src = fetch_placid_uploads()
    print("Placid:"); ptv = build_placid(placid_src)
    indent(ptv)
    ET.ElementTree(_scrub(ptv)).write(PLACID_OUTPUT, encoding="UTF-8", xml_declaration=True)
    print(f"Wrote {PLACID_OUTPUT}")
    print(f"Channels: {len(ptv.findall('channel'))}, programmes: {len(ptv.findall('programme'))}")

    print("40 Media Group:")
    mtv40 = build_40media()
    if mtv40 is not None:
        indent(mtv40)
        ET.ElementTree(_scrub(mtv40)).write(MEDIA40_OUTPUT, encoding="UTF-8", xml_declaration=True)
        print(f"Wrote {MEDIA40_OUTPUT}")
        print(f"Channels: {len(mtv40.findall('channel'))}, programmes: {len(mtv40.findall('programme'))}")

    print(f"Fetching {LOCO_URL} ...")
    loco_src = fetch_xml_safe(LOCO_URL, "Locomotion", headers=BROWSER_HEADERS)
    print("Locomotion:"); ltv = build_locomotion(loco_src)
    if ltv is not None:
        indent(ltv)
        ET.ElementTree(_scrub(ltv)).write(LOCO_OUTPUT, encoding="UTF-8", xml_declaration=True)
        print(f"Wrote {LOCO_OUTPUT} ({len(ltv.findall('programme'))} programmes)")
    else:
        print(f"  Locomotion feed empty/unavailable - keeping existing {LOCO_OUTPUT}")

    print("Webchnl dummies:")
    dtv = build_dummies()
    indent(dtv)
    ET.ElementTree(_scrub(dtv)).write(DUMMIES_OUTPUT, encoding="UTF-8", xml_declaration=True)
    print(f"Wrote {DUMMIES_OUTPUT} ({len(dtv.findall('channel'))} channels, {len(dtv.findall('programme'))} programmes)")

    save_desc_cache(cache)

if __name__ == "__main__":
    main()

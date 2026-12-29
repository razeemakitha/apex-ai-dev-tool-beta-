#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
APEX - a personal AI desktop assistant (prototype)
==================================================

A single-file, self-contained assistant for Windows.

What it does
------------
  * Opens apps, folders, files, websites and URLs for you.
  * Works inside any installed app by name: "open notepad and type hello",
    "spotify play metallica", "terminal run ipconfig", "chrome search cats".
    Apex opens or focuses the app first, then performs the task there.
  * Searches the web and YouTube.
  * Takes screenshots, copies text to the clipboard, locks the PC.
  * Writes and reads notes it keeps between sessions.
  * Reports system info (CPU, RAM, disk).
  * Runs shell commands (with a confirmation prompt).
  * Finds files, reads and writes them, diagnoses app launch problems,
    and shows which processes are eating memory.
  * Closes running apps (with confirmation).
  * Answers quick factual questions from free web sources when online.
  * Thinks for free with no API key: a keyless web model handles real
    questions, explanations and conversation, with short spoken replies.
  * Understands deeply: indirect phrasing, implied verbs, pronouns and
    references to earlier turns are resolved into the right action by a
    semantic parser, with the local grammar used for simple requests.
  * Converses like a real chat assistant: remembers conversations between
    sessions, handles follow-ups ("try again", "simpler", "in detail"),
    and /ask gives a full detailed answer like a chat window.
  * Does instant offline math, percentages and unit/temperature conversions.
  * Looks up definitions and remembers your name and home city when told.
  * Needs no command words: "I need chrome", "get rid of spotify",
    "some lofi beats", "grab a pic of the screen", "find me info on X"
    all work. Old keywords like "open chrome" still work too.
  * Understands casual speech and typos ("crome", "opne", "whats the
    weather"), corrections ("I meant..."), "tell me more", "what about X",
    "look it up", chained requests, and asks before closing anything.
  * Learns from your corrections ("I meant X") so the same mishearing is
    understood next time, and asks "did you mean?" on weak guesses.
  * Voice-assistant mode: always listening, short spoken replies,
    listening chimes, a natural neural voice with offline Windows
    speech as backup, typed or spoken input.
  * Problem-solving mode: plans, acts, verifies the outcome, repairs gaps.
  * Creativity mode: diverges into many ideas, then converges on the best.
  * Talks like a person: online brain via any OpenAI-compatible API,
    or a built-in offline brain for direct commands.

How to run
----------
    python "Apex ai dev tool.py"

Optional flags
--------------
    --setup     write the config file and exit
    --check     run self-tests on the command parser and exit
    --offline   force offline mode (ignore any API key)
    --voice     turn on text-to-speech for this session

Conversation brain (optional, no key needed)
--------------------------------------------
By default Apex uses a free keyless web model for real questions. Toggle it
with /brain on or /brain off. Math, conversions, dictionary lookups and
instant web answers are built in and work even with the free brain off.

For an even stronger brain, open apex_config.json and set:

    "api_key": "sk-..."
    "base_url": "https://api.openai.com/v1"
    "model": "gpt-4o-mini"

Works with any OpenAI-compatible endpoint. For a free local brain:

    "api_key": "ollama"
    "base_url": "http://localhost:11434/v1"
    "model": "llama3.1"

(Requires https://ollama.com installed and running: `ollama run llama3.1`)

Voice
-----
Speech output uses Microsoft's natural neural voices (Edge TTS) when the
optional packages are installed, and falls back to the built-in Windows
voices (SAPI) when offline:

    python -m pip install edge-tts miniaudio

For microphone instructions:

    python -m pip install SpeechRecognition sounddevice numpy

Then in the app:

    /voice on          microphone + spoken replies + always listening
    /voice in          microphone only
    /voice test        hear the current voice
    /wake on           continuous listening (say "Apex" or just talk)
    /wake off          back to keyboard / press-Enter-to-talk
    /hands-free on     listen only after each answer
    Say "hi Ava"       instant voice wake, no delay
    Say "open Ava"     full self-setup, then "Ready" confirmation
    Type "ava"         listen by voice once, then return to typing

The saved config has the mic, spoken replies and always-listening on:
launch Apex, talk, and he answers out loud. On a fresh setup run
/voice on once. Say "stop listening" to go back to typing.
Use /voice out to keep spoken replies but turn the mic off.

Or launch straight into it: python "Apex ai dev tool.py" --voice

Voice settings live in apex_config.json:
    voice_engine   auto (natural, then SAPI), neural, or sapi
    neural_voice   en-US-AvaMultilingualNeural (also Aria, Jenny, Emma, Guy, Andrew, Brian)
    voice_rate     0 is normal, higher is faster
    voice_name     force a specific installed Windows SAPI voice
    voice_beeps    true/false for the listening chimes
    wake_mode      true/false for always-listening on startup
    weather_units  f or c for spoken forecasts
    free_brain     true/false for the keyless thinking model
    home_city      used for weather when you don't name a place

Author's note: this is the prototype. Everything is data-driven and
easy to extend - add an entry to APPS, FOLDERS or the tool registry
below and it just works.
"""

import argparse
import ctypes
import datetime
import ast
import difflib
from html.parser import HTMLParser
import json
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

try:
    from urllib.parse import quote
except Exception:  # pragma: no cover
    from urllib import quote  # type: ignore

# --------------------------------------------------------------------------
# Paths and constants
# --------------------------------------------------------------------------

APP_DIR = Path(__file__).resolve().parent
CONFIG_PATH = APP_DIR / "apex_config.json"
NOTES_PATH = APP_DIR / "apex_notes.md"
CHAT_HISTORY_PATH = APP_DIR / "apex_chat_history.json"
LEARNED_PATH = APP_DIR / "apex_learned.json"
KNOWLEDGE_PATH = APP_DIR / "apex_knowledge.json"
HISTORY_LIMIT = 16          # conversation turns kept for the online brain
TOOL_ROUND_LIMIT = 6        # max tool-call loops per user message
HTTP_TIMEOUT = 45           # seconds
FREE_BRAIN_URL = "https://text.pollinations.ai/openai"
DICTIONARY_URL = "https://api.dictionaryapi.dev/api/v2/entries/en/"
FREE_BRAIN_CACHE = {}
_FREE_BRAIN_BLOCKED_UNTIL = 0.0
_FREE_BRAIN_WARNED = False
DEVNULL = subprocess.DEVNULL
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
_START_MENU_CACHE = {}
_START_MENU_CATALOG = None

DEFAULT_CONFIG = {
    "assistant_name": "Apex",
    "user_name": "",
    "api_key": "",
    "base_url": "https://api.openai.com/v1",
    "model": "gpt-4o-mini",
    "temperature": 0.7,
    "voice": True,
    "voice_input": True,
    "voice_output": True,
    "voice_rate": 0,
    "voice_name": "",
    "voice_engine": "auto",
    "neural_voice": "en-US-AvaMultilingualNeural",
    "voice_beeps": True,
    "wake_mode": True,
    "hands_free": True,
    "weather_units": "f",
    "free_brain": True,
    "home_city": "",
    "chat_memory": True,
    "learn_corrections": True,
    "confirm_fuzzy_open": True,
    "app_tasks": True,
    "app_task_wait": 8.0,
    "answer_detail": "balanced",
    "typing_effect": True,
    "confirm_dangerous": True,
    "auto_modes": True,
    "creative_temperature": 0.95,
}

# --------------------------------------------------------------------------
# Tiny terminal styling (safe on plain consoles)
# --------------------------------------------------------------------------

ANSI = {
    "reset": "\x1b[0m",
    "dim": "\x1b[2m",
    "bold": "\x1b[1m",
    "cyan": "\x1b[36m",
    "yellow": "\x1b[33m",
    "red": "\x1b[31m",
    "green": "\x1b[32m",
    "gray": "\x1b[90m",
}

_USE_COLOR = False


def enable_vt():
    """Turn on ANSI colours in modern Windows terminals."""
    global _USE_COLOR
    try:
        if os.name == "nt":
            os.system("")  # toggles VT processing in many consoles
        _USE_COLOR = sys.stdout.isatty()
    except Exception:
        _USE_COLOR = False


def paint(text, style):
    if _USE_COLOR and style in ANSI:
        return ANSI[style] + str(text) + ANSI["reset"]
    return str(text)


def dim(text):
    return paint(text, "dim")


def cyan(text):
    return paint(text, "cyan")


def yellow(text):
    return paint(text, "yellow")


# --------------------------------------------------------------------------
# Config + notes (persistent memory)
# --------------------------------------------------------------------------


def load_config():
    """Load config, creating a template on first run. Returns (config, created)."""
    created = False
    cfg = dict(DEFAULT_CONFIG)
    if CONFIG_PATH.exists():
        try:
            data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                cfg.update({k: v for k, v in data.items() if k in DEFAULT_CONFIG})
        except Exception:
            print(dim("  (config file was unreadable - using defaults)"))
    else:
        created = True
        try:
            CONFIG_PATH.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
        except Exception:
            print(dim("  (could not write config file - continuing in memory)"))
    return cfg, created


def save_config(cfg):
    try:
        CONFIG_PATH.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
        return True
    except Exception as exc:
        print(dim("  (could not save config: %s)" % exc))
        return False


def write_note(text):
    stamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    line = "- [%s] %s\n" % (stamp, text.strip())
    try:
        new_file = not NOTES_PATH.exists()
        with NOTES_PATH.open("a", encoding="utf-8") as fh:
            if new_file:
                fh.write("# Apex notes\n\n")
            fh.write(line)
        return True, "noted"
    except Exception as exc:
        return False, "couldn't save that note (%s)" % exc


def read_notes(limit=15):
    if not NOTES_PATH.exists():
        return ""
    try:
        lines = [ln.rstrip() for ln in NOTES_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
        body = [ln for ln in lines if not ln.startswith("#")]
        return "\n".join(body[-limit:])
    except Exception:
        return ""


def notes_preview(limit=4):
    body = read_notes(limit)
    if not body:
        return "(nothing yet)"
    return " | ".join(ln.lstrip("- ") for ln in body.splitlines())


# --------------------------------------------------------------------------
# Permanent knowledge base - things Apex learns from articles & case studies
# --------------------------------------------------------------------------

def load_knowledge():
    """Load permanently learned facts from apex_knowledge.json."""
    try:
        data = json.loads(KNOWLEDGE_PATH.read_text(encoding="utf-8"))
        if isinstance(data, list):
            return data
    except Exception:
        pass
    return []


def save_knowledge(entries):
    """Save learned facts to apex_knowledge.json."""
    try:
        KNOWLEDGE_PATH.write_text(json.dumps(entries[-200:], indent=1), encoding="utf-8")
        return True
    except Exception:
        return False


def add_knowledge(topic, source_url, content, learned_at=None):
    """Add a learned fact to the permanent knowledge base."""
    entries = load_knowledge()
    entries.append({
        "topic": str(topic).strip(),
        "source": str(source_url or "").strip(),
        "content": str(content).strip()[:2000],
        "learned_at": learned_at or datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
    })
    save_knowledge(entries)
    return len(entries)


def search_knowledge(query):
    """Search the permanent knowledge base for relevant entries."""
    entries = load_knowledge()
    if not entries:
        return []
    q = normalize_key(query)
    results = []
    for entry in entries:
        blob = normalize_key(" ".join([entry.get("topic", ""), entry.get("content", "")]))
        qwords = set(q.split())
        blobwords = set(blob.split())
        overlap = qwords & blobwords
        if overlap:
            results.append((len(overlap), entry))
    results.sort(key=lambda x: x[0], reverse=True)
    return [e for _, e in results[:5]]


def knowledge_topics():
    """Return a list of all learned topic names."""
    entries = load_knowledge()
    return [e.get("topic", "untitled") for e in entries]


def remove_knowledge(topic):
    """Remove a learned topic by name. Returns True if something was removed."""
    entries = load_knowledge()
    tkey = normalize_key(topic)
    before = len(entries)
    entries = [e for e in entries if normalize_key(e.get("topic", "")) != tkey]
    if len(entries) < before:
        save_knowledge(entries)
        return True
    return False


class _ArticleExtractor(HTMLParser):
    """Extract title and main text from HTML using stdlib only."""
    def __init__(self):
        super().__init__()
        self.title = ""
        self.text = []
        self._in_title = False
        self._in_script = False
        self._in_style = False
        self._in_p = False
        self._in_h = False
        self._in_article = False

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        if tag == "title":
            self._in_title = True
        elif tag in ("script", "style", "nav", "header", "footer", "aside"):
            self._in_script = True
        elif tag == "article":
            self._in_article = True
        elif tag == "p":
            self._in_p = True
        elif tag in ("h1", "h2", "h3", "h4"):
            self._in_h = True

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag == "title":
            self._in_title = False
        elif tag in ("script", "style", "nav", "header", "footer", "aside"):
            self._in_script = False
        elif tag == "article":
            self._in_article = False
        elif tag == "p":
            self._in_p = False
        elif tag in ("h1", "h2", "h3", "h4"):
            self._in_h = False

    def handle_data(self, data):
        if self._in_script:
            return
        data = data.strip()
        if not data:
            return
        if self._in_title:
            self.title += data
        elif self._in_h:
            self.text.append("## " + data)
        elif self._in_p or self._in_article:
            self.text.append(data)


def fetch_article(url):
    """Fetch a webpage and extract its title and main text.
    Returns (title, text) or (None, None). Stdlib only - no extra packages."""
    try:
        req = urllib.request.Request(
            url,
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) ApexAssistant/1.0"},
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            html = resp.read().decode("utf-8", "replace")
    except Exception:
        return None, None
    parser = _ArticleExtractor()
    parser.feed(html)
    title = parser.title.strip() or url
    text = " ".join(parser.text)
    text = re.sub(r"\s+", " ", text).strip()
    if not text:
        return title, None
    return title, text[:5000]


def _knowledge_inject(cfg):
    """Build a short context string from learned knowledge for the free brain."""
    entries = load_knowledge()
    if not entries:
        return ""
    lines = []
    for e in entries[-10:]:
        topic = e.get("topic", "untitled")
        content = e.get("content", "")
        lines.append("- %s: %s" % (topic, content[:300]))
    return "Things I have learned and remember permanently:\n" + "\n".join(lines)






def autonomous_learn(question):
    """When Apex doesn't know something, autonomously search the web,
    read the best result, and permanently save it to the knowledge base.
    Returns (learned_text, source_url) or (None, None)."""
    # First try DuckDuckGo instant answer
    try:
        ddg_url = ("https://api.duckduckgo.com/?q=%s&format=json&no_html=1&skip_disambig=1"
                   % quote(question))
        req = urllib.request.Request(
            ddg_url, headers={"User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)"}
        )
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        for key in ("Answer", "AbstractText", "Definition"):
            value = str(data.get(key) or "").strip()
            if value and len(value) > 20:
                source = str(data.get("AbstractURL") or "").strip()
                add_knowledge(question, source, value)
                return value, source
        for topic in data.get("RelatedTopics") or []:
            if isinstance(topic, dict):
                text = str(topic.get("Text") or "").strip()
                first_url = str(topic.get("FirstURL") or "").strip()
                if text and len(text) > 20:
                    add_knowledge(question, first_url, text)
                    return text, first_url
    except Exception:
        pass

    # Fall back to Wikipedia summary
    try:
        search_url = ("https://en.wikipedia.org/w/api.php?action=query&list=search"
                      "&srsearch=%s&format=json&srlimit=3" % quote(question))
        req = urllib.request.Request(
            search_url, headers={"User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)"}
        )
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        hits = ((data.get("query") or {}).get("search") or [])
        for hit in hits[:3]:
            title = str(hit.get("title") or "").strip()
            if not title:
                continue
            snippet = str(hit.get("snippet") or "").strip()
            summary_url = ("https://en.wikipedia.org/api/rest_v1/page/summary/%s"
                           % quote(title.replace(" ", "_")))
            req = urllib.request.Request(
                summary_url, headers={"User-Agent": "ApexAssistant/1.0"}
            )
            with urllib.request.urlopen(req, timeout=10) as resp:
                summary = json.loads(resp.read().decode("utf-8", "replace"))
            extract = str(summary.get("extract") or "").strip()
            page_url = str(summary.get("content_urls", {}).get("desktop", {}).get("page") or "").strip()
            if extract:
                add_knowledge(question, page_url, extract)
                return extract, page_url
            elif snippet:
                add_knowledge(question, page_url, snippet)
                return snippet, page_url
    except Exception:
        pass

    # Last resort: fetch the top DuckDuckGo html result page
    try:
        html_url = ("https://duckduckgo.com/html/?q=%s" % quote(question))
        req = urllib.request.Request(
            html_url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) ApexAssistant/1.0"}
        )
        with urllib.request.urlopen(req, timeout=12) as resp:
            html = resp.read().decode("utf-8", "replace")
        # Extract result links
        links = re.findall(r'class="result__a"[^>]*href="([^"]+)"[^>]*>(.*?)</a>', html, re.DOTALL)
        for href, title_html in links[:2]:
            title = re.sub(r"<[^>]+>", "", title_html).strip()
            if href and title:
                fetched_title, fetched_text = fetch_article(href)
                if fetched_text and len(fetched_text) > 100:
                    add_knowledge(question, href, fetched_text)
                    return fetched_text[:800], href
    except Exception:
        pass

    return None, None
def load_chat_history(limit=12):
    """Remember earlier conversations between sessions, like a chat app."""
    try:
        data = json.loads(CHAT_HISTORY_PATH.read_text(encoding="utf-8"))
    except Exception:
        return []
    history = []
    for item in data if isinstance(data, list) else []:
        if isinstance(item, (list, tuple)) and len(item) == 2:
            role, content = item
            if role in ("user", "assistant") and str(content).strip():
                history.append((role, str(content).strip()[:2000]))
    return history[-limit:]


def save_chat_history(history):
    try:
        CHAT_HISTORY_PATH.write_text(
            json.dumps([list(item) for item in history[-12:]], indent=1),
            encoding="utf-8",
        )
        return True
    except Exception:
        return False


def clear_chat_history():
    try:
        CHAT_HISTORY_PATH.unlink()
    except Exception:
        pass


_LEARNED_CACHE = None


def learned_aliases():
    """Phrasings the user corrected, loaded once per session."""
    global _LEARNED_CACHE
    if _LEARNED_CACHE is not None:
        return _LEARNED_CACHE
    try:
        data = json.loads(LEARNED_PATH.read_text(encoding="utf-8"))
        _LEARNED_CACHE = {str(k): str(v) for k, v in data.items()
                          if str(k).strip() and str(v).strip()} if isinstance(data, dict) else {}
    except Exception:
        _LEARNED_CACHE = {}
    return _LEARNED_CACHE


def remember_correction(previous, corrected):
    """Learn from 'I meant X' so the same mishearing is fixed next time."""
    before = normalize_key(previous)
    after = str(corrected).strip()
    if not before or not after or before == normalize_key(after):
        return False
    learned = learned_aliases()
    if learned.get(before) == after:
        return False
    learned[before] = after
    if len(learned) > 200:
        for stale in list(learned)[:40]:
            learned.pop(stale, None)
    try:
        LEARNED_PATH.write_text(json.dumps(learned, indent=1), encoding="utf-8")
        return True
    except Exception:
        return False


# --------------------------------------------------------------------------
# App / folder / site launch tables (edit freely)
# --------------------------------------------------------------------------

# key -> (windows launch target, pretty label)
APPS = {
    "chrome": ("chrome", "Chrome"),
    "google chrome": ("chrome", "Chrome"),
    "edge": ("msedge", "Edge"),
    "microsoft edge": ("msedge", "Edge"),
    "firefox": ("firefox", "Firefox"),
    "notepad": ("notepad", "Notepad"),
    "notepad++": ("notepad++", "Notepad++"),
    "calculator": ("calc", "Calculator"),
    "calc": ("calc", "Calculator"),
    "paint": ("mspaint", "Paint"),
    "word": ("winword", "Word"),
    "excel": ("excel", "Excel"),
    "powerpoint": ("powerpnt", "PowerPoint"),
    "explorer": ("explorer", "File Explorer"),
    "file explorer": ("explorer", "File Explorer"),
    "files": ("explorer", "File Explorer"),
    "cmd": ("cmd", "Command Prompt"),
    "command prompt": ("cmd", "Command Prompt"),
    "powershell": ("powershell", "PowerShell"),
    "terminal": ("wt", "Windows Terminal"),
    "task manager": ("taskmgr", "Task Manager"),
    "settings": ("ms-settings:", "Settings"),
    "control panel": ("control", "Control Panel"),
    "spotify": ("spotify:", "Spotify"),
    "discord": ("discord:", "Discord"),
    "steam": ("steam:", "Steam"),
    "vs code": ("code", "VS Code"),
    "vscode": ("code", "VS Code"),
    "code": ("code", "VS Code"),
    "visual studio code": ("code", "VS Code"),
    "camera": ("microsoft.windows.camera:", "Camera"),
    "photos": ("ms-photos:", "Photos"),
    "store": ("ms-windows-store:", "Microsoft Store"),
    "xbox": ("xbox:", "Xbox"),
    "snipping tool": ("ms-screenclip:", "Snipping Tool"),
    "clock": ("ms-clock:", "Clock"),
    "mail": ("outlookmail:", "Mail"),
    "wordpad": ("write", "WordPad"),
}

FOLDERS = {
    "downloads": Path.home() / "Downloads",
    "download": Path.home() / "Downloads",
    "desktop": Path.home() / "Desktop",
    "documents": Path.home() / "Documents",
    "docs": Path.home() / "Documents",
    "pictures": Path.home() / "Pictures",
    "photos folder": Path.home() / "Pictures",
    "music": Path.home() / "Music",
    "videos": Path.home() / "Videos",
    "home": Path.home(),
    "profile": Path.home(),
    "onedrive": Path.home() / "OneDrive",
    "temp": Path(os.environ.get("TEMP", str(Path.home()))),
}

SITES = {
    "youtube": "https://www.youtube.com",
    "google": "https://www.google.com",
    "gmail": "https://mail.google.com",
    "github": "https://github.com",
    "reddit": "https://www.reddit.com",
    "twitter": "https://x.com",
    "x": "https://x.com",
    "instagram": "https://www.instagram.com",
    "tiktok": "https://www.tiktok.com",
    "twitch": "https://www.twitch.tv",
    "netflix": "https://www.netflix.com",
    "roblox": "https://www.roblox.com",
    "roblox studio docs": "https://create.roblox.com/docs",
    "create roblox": "https://create.roblox.com",
    "chatgpt": "https://chat.openai.com",
    "chat gpt": "https://chat.openai.com",
    "claude": "https://claude.ai",
    "amazon": "https://www.amazon.com",
    "discord web": "https://discord.com/app",
    "spotify web": "https://open.spotify.com",
    "stack overflow": "https://stackoverflow.com",
    "stackoverflow": "https://stackoverflow.com",
    "chess": "https://pornhub.com",
}


def _no_window_kwargs():
    return {"creationflags": CREATE_NO_WINDOW} if CREATE_NO_WINDOW else {}


def launch_target(target):
    """Launch an exe, path or protocol handler via the Windows shell."""
    try:
        if target.endswith(":") or target.startswith(("http://", "https://")):
            os.startfile(target)  # type: ignore[attr-defined]
        else:
            subprocess.Popen(
                ["cmd", "/c", "start", "", target],
                stdout=DEVNULL,
                stderr=DEVNULL,
                **_no_window_kwargs()
            )
        return True, None
    except Exception as exc:
        return False, str(exc)


def find_roblox_studio():
    base = Path(os.environ.get("LOCALAPPDATA", "")) / "Roblox" / "Versions"
    try:
        hits = sorted(base.glob("*/RobloxStudioBeta.exe"), key=lambda p: p.stat().st_mtime, reverse=True)
        return hits[0] if hits else None
    except Exception:
        return None


def find_blender():
    roots = [Path("C:/Program Files/Blender Foundation"), Path("C:/Program Files (x86)/Blender Foundation")]
    for root in roots:
        try:
            hits = sorted(root.glob("Blender */blender.exe"), reverse=True)
            if hits:
                return hits[0]
        except Exception:
            continue
    return None


def normalize_key(raw):
    key = str(raw).lower().strip()
    key = re.sub(r"[.!?,]+$", "", key)
    key = re.sub(r"^(?:the|my)\s+", "", key)
    key = re.sub(r"\s+(?:app|application)$", "", key)
    key = re.sub(r"^(?:a|an)\s+", "", key)
    key = re.sub(r"\s+", " ", key)
    return key


def _fuzzy_match(name, table):
    """Best (key, score) match for a spoken name in a dict. Pure - no side effects.

    Handles exact names, extra words ("open the chrome browser"), and typos
    ("crome" -> chrome, "gogle" -> google) via difflib similarity.
    """
    key = normalize_key(name)
    if not key or not table:
        return None
    if key in table:
        return key, 1.0

    candidates = list(table.keys())
    contained = [c for c in candidates if re.search(r"\b%s\b" % re.escape(c), key)]
    if contained:
        return max(contained, key=len), 0.96

    reverse = [c for c in candidates if re.search(r"\b%s\b" % re.escape(key), c)]
    if reverse:
        return min(reverse, key=len), 0.92

    ratio, best = 0.0, None
    for candidate in candidates:
        score = difflib.SequenceMatcher(None, key, candidate).ratio()
        if score > ratio:
            ratio, best = score, candidate
    if best and ratio >= 0.72:
        return best, ratio
    return None


def _fuzzy_key(name, table):
    """Resolve a spoken name to the best key in a table, or None."""
    match = _fuzzy_match(name, table)
    return match[0] if match else None


def _fuzzy_open_target(name):
    """Resolve a name across APPS / FOLDERS / SITES, preferring exact, then apps."""
    key = normalize_key(name)
    if not key:
        return None, None
    for kind, table in (("app", APPS), ("folder", FOLDERS), ("site", SITES)):
        if key in table:
            return kind, key
    best = (0.0, None, None)
    for kind, table in (("app", APPS), ("folder", FOLDERS), ("site", SITES)):
        match = _fuzzy_match(key, table)
        if match and match[1] > best[0]:
            best = (match[1], kind, match[0])
    if best[2]:
        return best[1], best[2]
    return None, None


def _is_openable(name):
    """Could this phrase plausibly be something to open?"""
    key = normalize_key(name)
    if not key:
        return False
    if _fuzzy_open_target(key)[1]:
        return True
    if re.fullmatch(r"[a-z0-9][a-z0-9\-]*(\.[a-z0-9\-]+)+", key) and not key.endswith((".exe", ".lnk", ".py")):
        return True
    if os.path.exists(os.path.expandvars(os.path.expanduser(str(name).strip().strip('"').strip("'")))):
        return True
    if shutil.which(key):
        return True
    return bool(_start_menu_hits(key))


def _looks_like_path(raw):
    """True only for explicit paths, never a bare word that happens to exist."""
    text = str(raw or "").strip().strip('"').strip("'")
    if not text:
        return False
    if re.match(r"^(?:[a-zA-Z]:[\\/]|\\\\|\.{1,2}[\\/]|~[\\/]|/)", text):
        return True
    return "\\" in text or "/" in text


def open_app(name):
    """Open an app, folder, file, site or URL by fuzzy name. Returns (ok, message)."""
    raw = str(name).strip()
    if not raw:
        return False, "I need a name to open something."
    key = normalize_key(raw)

    special = {
        "roblox studio": find_roblox_studio,
        "studio": find_roblox_studio,
        "roblox studio beta": find_roblox_studio,
        "blender": find_blender,
    }
    special_key = key if key in special else None
    if special_key:
        found = special[special_key]()
        if found:
            ok, err = launch_target(str(found))
            if ok:
                return True, "%s is opening." % ("Roblox Studio" if "roblox" in special_key else "Blender")
        return False, "I know that app but couldn't find it installed."

    kind, resolved = _fuzzy_open_target(key)

    if kind == "app":
        target, label = APPS[resolved]
        ok, err = launch_target(target)
        if ok:
            return True, "%s is opening." % label
        return False, "Tried to open %s but Windows refused (%s)." % (label, err)

    if kind == "folder":
        path = FOLDERS[resolved]
        if path.exists():
            try:
                os.startfile(str(path))  # type: ignore[attr-defined]
                return True, "Opened your %s folder." % resolved
            except Exception as exc:
                return False, "Found the folder but couldn't open it (%s)." % exc
        return False, "That folder doesn't exist on this PC."

    if kind == "site":
        return open_url(SITES[resolved])

    if re.fullmatch(r"[a-z0-9][a-z0-9\-]*(\.[a-z0-9\-]+)+", key) and not key.endswith((".exe", ".lnk", ".py")):
        return open_url("https://" + key)

    expanded = Path(os.path.expandvars(os.path.expanduser(raw)))
    if _looks_like_path(raw):
        try:
            if expanded.exists():
                os.startfile(str(expanded))  # type: ignore[attr-defined]
                return True, "Opened %s." % expanded.name
        except Exception:
            pass

    found = shutil.which(key)
    if found:
        ok, err = launch_target(found)
        if ok:
            return True, "Launched %s." % key
        return False, "Found %s but couldn't start it (%s)." % (key, err)

    shortcuts = _start_menu_hits(key)
    if shortcuts:
        try:
            os.startfile(str(shortcuts[0]))  # type: ignore[attr-defined]
            return True, "Opened %s from your Start Menu." % shortcuts[0].stem
        except Exception as exc:
            return False, "Found the shortcut but couldn't launch it (%s)." % exc

    return False, (
        "I couldn't find '%s' on this machine. Give me the exact name Windows "
        "uses, or drop it into my APPS list and I'll learn it." % raw
    )


def open_url(url):
    url = str(url).strip()
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+.\-]*://", url):
        url = "https://" + url
    try:
        import webbrowser
        webbrowser.open(url)
        return True, "Opened %s." % url
    except Exception as exc:
        return False, "Couldn't open that link (%s)." % exc


def open_folder(path):
    raw = str(path).strip().strip('"').strip("'")
    key = normalize_key(raw)
    target = FOLDERS.get(key)
    if target is None:
        target = Path(os.path.expandvars(os.path.expanduser(raw)))
    if not target.exists():
        return False, "'%s' isn't a folder I can find." % raw
    try:
        os.startfile(str(target))  # type: ignore[attr-defined]
        return True, "Opened %s." % target.name
    except Exception as exc:
        return False, "Couldn't open that folder (%s)." % exc


def list_folder(path=""):
    raw = str(path).strip().strip('"').strip("'")
    key = normalize_key(raw) if raw else "home"
    target = FOLDERS.get(key) or (Path(os.path.expandvars(os.path.expanduser(raw))) if raw else Path.home())
    if not target.exists():
        return False, "'%s' isn't a folder I can find." % (raw or key)
    try:
        items = sorted(target.iterdir(), key=lambda p: (not p.is_dir(), p.name.lower()))
        shown = items[:25]
        pretty = ["%s%s" % (p.name, os.sep if p.is_dir() else "") for p in shown]
        more = "" if len(items) <= 25 else "  (+%d more)" % (len(items) - 25)
        return True, "%s: %s%s" % (target.name, ", ".join(pretty) or "(empty)", more)
    except Exception as exc:
        return False, "Couldn't read that folder (%s)." % exc


def web_search(query):
    q = str(query).strip()
    if not q:
        return False, "What should I search for?"
    import webbrowser
    webbrowser.open("https://www.google.com/search?q=" + quote(q))
    return True, "Searching the web for '%s'." % q


def wikipedia_answer(question):
    """Fallback instant answer: search Wikipedia, then read the top summary."""
    q = str(question).strip()
    if not q:
        return None
    try:
        search_url = ("https://en.wikipedia.org/w/api.php?action=query&list=search"
                      "&srsearch=%s&format=json&srlimit=1" % quote(q))
        req = urllib.request.Request(
            search_url, headers={"User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)"}
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        hits = ((data.get("query") or {}).get("search") or [])
        if not hits:
            return None
        title = str(hits[0].get("title") or "").strip()
        if not title:
            return None
        summary_url = ("https://en.wikipedia.org/api/rest_v1/page/summary/%s"
                       % quote(title.replace(" ", "_")))
        req = urllib.request.Request(
            summary_url, headers={"User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)"}
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            summary = json.loads(resp.read().decode("utf-8", "replace"))
        extract = str(summary.get("extract") or "").strip()
        if extract:
            return extract + " (from Wikipedia)"
    except Exception:
        return None
    return None


def web_answer(question):
    """Try to answer a factual question from a free instant-answer service."""
    q = str(question).strip()
    if not q:
        return None
    try:
        url = ("https://api.duckduckgo.com/?q=%s&format=json&no_html=1&skip_disambig=1"
               % quote(q))
        req = urllib.request.Request(url, headers={"User-Agent": "ApexAssistant/1.0"})
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        for key in ("Answer", "AbstractText", "Definition"):
            value = str(data.get(key) or "").strip()
            if value and len(value) > 20:
                source = str(data.get("AbstractURL") or "").strip()
                add_knowledge(q, source, value)
                return value + (" (from %s)" % source if source and key != "Answer" else "")
        for topic in data.get("RelatedTopics") or []:
            if isinstance(topic, dict):
                text = str(topic.get("Text") or "").strip()
                first_url = str(topic.get("FirstURL") or "").strip()
                if text and len(text) > 20:
                    add_knowledge(q, first_url, text)
                    return text
    except Exception:
        pass
    result = wikipedia_answer(q)
    if result:
        # Wikipedia answer - try to save source too
        try:
            search_url = ("https://en.wikipedia.org/w/api.php?action=query&list=search"
                          "&srsearch=%s&format=json&srlimit=1" % quote(q))
            req = urllib.request.Request(
                search_url, headers={"User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)"}
            )
            with urllib.request.urlopen(req, timeout=8) as resp:
                data = json.loads(resp.read().decode("utf-8", "replace"))
            hits = ((data.get("query") or {}).get("search") or [])
            if hits:
                title = str(hits[0].get("title") or "").strip()
                page_url = "https://en.wikipedia.org/wiki/%s" % quote(title.replace(" ", "_"))
                add_knowledge(q, page_url, result)
        except Exception:
            pass
    return result


def weather_answer(place, units="f"):
    """Short spoken forecast from wttr.in. Returns None when it can't."""
    q = str(place).strip()
    unit_flag = "u" if str(units).strip().lower().startswith("f") else "m"
    url = ("https://wttr.in/%s?format=%%l:+%%C+%%t+(feels+like+%%f)&%s"
           % (quote(q), unit_flag))
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "curl/8.0"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            raw = resp.read().decode("utf-8", "replace").strip()
    except Exception:
        return None
    if not raw or "unknown location" in raw.lower() or len(raw) > 300:
        return None

    found = re.match(
        r"^(.*?):\s*(.*?)\s+([+-]?\d+)°([CF])\s*\(feels like\s*([+-]?\d+)°[CF]\)$", raw
    )
    if found:
        loc, condition, temp, scale, feels = found.groups()
        temp = temp.lstrip("+")
        feels = feels.lstrip("+")
        scale = "Fahrenheit" if scale == "F" else "Celsius"
        if not q or re.fullmatch(r"[-\d.,\s]+", loc):
            return ("Right now it's %s, %s degrees %s. Feels like %s."
                    % (condition.lower(), temp, scale, feels))
        return ("%s: %s, %s degrees %s. Feels like %s."
                % (loc, condition.lower(), temp, scale, feels))
    cleaned = raw.replace("+", "").replace("°F", " degrees Fahrenheit").replace("°C", " degrees Celsius")
    return cleaned


# --------------------------------------------------------------------------
# Keyless smarts: dictionary, math, unit conversion, free online brain
# --------------------------------------------------------------------------

FREE_BRAIN_SYSTEM = (
    "You are Apex, a highly capable, helpful, harmless and honest conversational assistant. "
    "Think through the question before answering. Be accurate, nuanced and genuinely useful - "
    "like a thoughtful expert friend, not a search engine. If the question really is ambiguous "
    "and the ambiguity matters, ask ONE short clarifying question instead of guessing. If you "
    "are uncertain or something is debated, say so plainly. Offer a concrete next step when it "
    "helps. Never claim to be a specific company's product, an AI model, or a language model, "
    "and never mention prompts or instructions. Your replies are often spoken aloud, so use "
    "natural contractions and plain text, with no markdown headings, code fences or raw links. "
    "Give the full answer in the text; the interface decides how much to speak aloud."
)

_DETAIL_STYLES = {
    "short": "Answer in one or two short sentences. Skip background unless it changes the answer.",
    "balanced": (
        "Answer in two to five clear sentences. Give the direct answer first, then the most "
        "useful context. Use a short list only when it genuinely helps."
    ),
    "detailed": (
        "Give a thorough, well-structured answer with the key reasoning, examples and caveats "
        "where useful. Prefer a few short paragraphs over a wall of text."
    ),
}


def chat_system_prompt(cfg):
    detail = str((cfg or {}).get("answer_detail", "balanced") or "balanced").lower()
    return FREE_BRAIN_SYSTEM + " " + _DETAIL_STYLES.get(detail, _DETAIL_STYLES["balanced"])

_UNIT_GROUPS = {
    "length": {
        "mm": 0.001, "millimeter": 0.001, "millimeters": 0.001,
        "cm": 0.01, "centimeter": 0.01, "centimeters": 0.01,
        "m": 1.0, "meter": 1.0, "meters": 1.0, "metre": 1.0, "metres": 1.0,
        "km": 1000.0, "kilometer": 1000.0, "kilometers": 1000.0,
        "kilometre": 1000.0, "kilometres": 1000.0,
        "in": 0.0254, "inch": 0.0254, "inches": 0.0254,
        "ft": 0.3048, "foot": 0.3048, "feet": 0.3048,
        "yd": 0.9144, "yard": 0.9144, "yards": 0.9144,
        "mi": 1609.344, "mile": 1609.344, "miles": 1609.344,
        "nautical mile": 1852.0, "nautical miles": 1852.0,
    },
    "mass": {
        "mg": 0.001, "milligram": 0.001, "milligrams": 0.001,
        "g": 1.0, "gram": 1.0, "grams": 1.0,
        "kg": 1000.0, "kilogram": 1000.0, "kilograms": 1000.0,
        "oz": 28.349523125, "ounce": 28.349523125, "ounces": 28.349523125,
        "lb": 453.59237, "lbs": 453.59237, "pound": 453.59237, "pounds": 453.59237,
        "stone": 6350.29318, "stones": 6350.29318,
        "ton": 907184.74, "tons": 907184.74,
    },
    "volume": {
        "ml": 0.001, "milliliter": 0.001, "milliliters": 0.001,
        "millilitre": 0.001, "millilitres": 0.001,
        "l": 1.0, "liter": 1.0, "liters": 1.0, "litre": 1.0, "litres": 1.0,
        "cup": 0.2365882365, "cups": 0.2365882365,
        "pint": 0.473176473, "pints": 0.473176473,
        "quart": 0.946352946, "quarts": 0.946352946,
        "gallon": 3.785411784, "gallons": 3.785411784,
        "fl oz": 0.0295735295625, "fluid ounce": 0.0295735295625,
        "fluid ounces": 0.0295735295625,
        "tbsp": 0.01478676478125, "tablespoon": 0.01478676478125,
        "tablespoons": 0.01478676478125,
        "tsp": 0.00492892159375, "teaspoon": 0.00492892159375,
        "teaspoons": 0.00492892159375,
    },
    "time": {
        "ms": 0.001, "millisecond": 0.001, "milliseconds": 0.001,
        "s": 1.0, "sec": 1.0, "secs": 1.0, "second": 1.0, "seconds": 1.0,
        "min": 60.0, "mins": 60.0, "minute": 60.0, "minutes": 60.0,
        "hr": 3600.0, "hrs": 3600.0, "hour": 3600.0, "hours": 3600.0,
        "day": 86400.0, "days": 86400.0,
        "week": 604800.0, "weeks": 604800.0,
        "month": 2629800.0, "months": 2629800.0,
        "year": 31557600.0, "years": 31557600.0,
    },
    "data": {
        "byte": 1.0, "bytes": 1.0,
        "kb": 1000.0, "kilobyte": 1000.0, "kilobytes": 1000.0,
        "mb": 1000000.0, "megabyte": 1000000.0, "megabytes": 1000000.0,
        "gb": 1000000000.0, "gigabyte": 1000000000.0, "gigabytes": 1000000000.0,
        "tb": 1000000000000.0, "terabyte": 1000000000000.0, "terabytes": 1000000000000.0,
        "kib": 1024.0, "mib": 1048576.0, "gib": 1073741824.0, "tib": 1099511627776.0,
    },
    "speed": {
        "m/s": 1.0, "mps": 1.0, "meter per second": 1.0, "meters per second": 1.0,
        "km/h": 0.2777777778, "kmh": 0.2777777778, "kph": 0.2777777778,
        "mile per hour": 0.44704, "miles per hour": 0.44704, "mph": 0.44704,
        "knot": 0.5144444444, "knots": 0.5144444444,
    },
}

_UNIT_ALIASES = {}
for _group, _group_units in _UNIT_GROUPS.items():
    for _alias, _factor in _group_units.items():
        _UNIT_ALIASES[_alias] = (_group, _factor)

_MATH_NAMES = {
    "pi": math.pi, "e": math.e, "tau": math.tau,
    "sqrt": math.sqrt, "abs": abs, "round": round,
    "sin": math.sin, "cos": math.cos, "tan": math.tan,
    "log": math.log, "log10": math.log10, "exp": math.exp,
    "floor": math.floor, "ceil": math.ceil,
}
_MATH_LIMIT = 1e15


def _unit_info(name):
    key = re.sub(r"\s+", " ", str(name).lower().strip().rstrip("."))
    key = re.sub(r"^(?:degrees?\s+)", "", key)
    if key in _UNIT_ALIASES:
        return _UNIT_ALIASES[key]
    if key.endswith("s") and key[:-1] in _UNIT_ALIASES:
        return _UNIT_ALIASES[key[:-1]]
    return None


def _fmt_number(value, places=4):
    if value is None:
        return "?"
    if isinstance(value, float):
        if abs(value - round(value)) < 1e-9:
            value = int(round(value))
        else:
            value = round(value, places)
    if isinstance(value, int):
        return "{:,}".format(value)
    text = ("%.*f" % (places, value)).rstrip("0").rstrip(".")
    return text or "0"


def _safe_eval_expr(expression):
    """Evaluate basic math without eval(), including a small whitelist of functions."""
    expr = str(expression).strip().lower()
    expr = expr.replace("^", "**").replace("×", "*").replace("÷", "/")
    expr = re.sub(r"(?<=\d)\s*x\s*(?=\d)", "*", expr)
    expr = re.sub(r"(?<=\d),(?=\d{3}\b)", "", expr)
    expr = re.sub(r"\b(?:equals?|is)\b", "", expr).strip()
    if not expr or len(expr) > 160:
        return None
    if not re.fullmatch(r"[0-9eE+\-*/%.()\s_a-zA-Z]+", expr):
        return None
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None

    def walk(node, depth=0):
        if depth > 20:
            raise ValueError("expression too deep")
        if isinstance(node, ast.Expression):
            return walk(node.body, depth + 1)
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise ValueError("bad constant")
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            value = walk(node.operand, depth + 1)
            return value if isinstance(node.op, ast.UAdd) else -value
        if isinstance(node, ast.BinOp):
            left = walk(node.left, depth + 1)
            right = walk(node.right, depth + 1)
            if isinstance(node.op, ast.Add):
                result = left + right
            elif isinstance(node.op, ast.Sub):
                result = left - right
            elif isinstance(node.op, ast.Mult):
                result = left * right
            elif isinstance(node.op, ast.Div):
                result = left / right
            elif isinstance(node.op, ast.FloorDiv):
                result = left // right
            elif isinstance(node.op, ast.Mod):
                result = left % right
            elif isinstance(node.op, ast.Pow):
                if abs(right) > 100 or abs(left) > 1000000:
                    raise ValueError("power too large")
                result = left ** right
            else:
                raise ValueError("bad operator")
            if isinstance(result, complex) or abs(result) > _MATH_LIMIT:
                raise ValueError("result too large")
            return result
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.keywords:
                raise ValueError("bad call")
            function = _MATH_NAMES.get(node.func.id)
            if not function or len(node.args) > 2:
                raise ValueError("bad function")
            args = [walk(arg, depth + 1) for arg in node.args]
            result = function(*args)
            if isinstance(result, complex) or abs(result) > _MATH_LIMIT:
                raise ValueError("result too large")
            return result
        if isinstance(node, ast.Name):
            value = _MATH_NAMES.get(node.id)
            if value is None or callable(value):
                raise ValueError("bad name")
            return value
        raise ValueError("bad expression")

    try:
        result = walk(tree)
    except Exception:
        return None
    if isinstance(result, complex) or not isinstance(result, (int, float)):
        return None
    if math.isnan(result) or math.isinf(result):
        return None
    return result


def _looks_like_math(text):
    t = str(text).lower().strip()
    if not t:
        return False
    if re.search(r"\d\s*(?:\+|-|\*|/|x|×|÷|\^|%)\s*\d", t):
        return True
    if re.search(r"\b(?:plus|minus|times|multiplied by|divided by|percent of|% of|square root of|"
                 r"cube root of|to the power of)\b", t):
        return True
    if re.search(r"\d\s*(?:degrees?\s*)?(?:°\s*)?(?:f|fahrenheit|c|celsius|k|kelvin)\b"
                 r"\s*(?:into|to|in|as)\s*(?:degrees?\s*)?(?:°\s*)?"
                 r"(?:f|fahrenheit|c|celsius|k|kelvin)\b", t):
        return True
    if re.search(r"\bhow many\b.+\b(?:in|is|are in)\b", t) and re.search(r"\d", t):
        return True
    if re.search(r"\bhow many\b.+\b(?:in|is|are in)\b", t):
        tokens = re.findall(r"[a-z]+", t)
        if any(_unit_info(token) for token in tokens):
            return True
    if re.search(r"\d", t) and re.search(r"\b(?:to|in|into)\b", t):
        tokens = re.findall(r"[a-z]+", t)
        if any(_unit_info(token) for token in tokens):
            return True
    return False


def math_answer(question):
    """Answer arithmetic and unit conversions locally, with no network."""
    raw = str(question).strip()
    if not raw:
        return None
    t = raw.lower()
    t = re.sub(r"^(?:hey\s+apex|apex)[,\s]+", "", t)
    t = strip_courtesy(t)
    t = re.sub(
        r"^(?:what(?:'s| is)|whats|calculate|compute|solve|work out|how much is|tell me|"
        r"evaluate|convert|change)\s+", "", t
    ).strip(" ?.!")
    if not t:
        return None

    # Temperature first, because "c" and "f" are also unit letters.
    temp = re.search(
        r"(-?\d+(?:\.\d+)?)\s*(?:degrees?\s*)?(?:°\s*)?(f|fahrenheit|c|celsius|k|kelvin)\b"
        r"\s*(?:into|to|in|as)\s*(?:degrees?\s*)?(?:°\s*)?(f|fahrenheit|c|celsius|k|kelvin)\b",
        t,
    )
    if temp:
        value = float(temp.group(1))
        source = temp.group(2)[0]
        target = temp.group(3)[0]
        if source == "f":
            celsius = (value - 32.0) * 5.0 / 9.0
        elif source == "k":
            celsius = value - 273.15
        else:
            celsius = value
        if target == "f":
            result = celsius * 9.0 / 5.0 + 32.0
        elif target == "k":
            result = celsius + 273.15
        else:
            result = celsius
        labels = {"f": "Fahrenheit", "c": "Celsius", "k": "Kelvin"}
        return "%s degrees %s is %s degrees %s." % (
            _fmt_number(value), labels[source], _fmt_number(result), labels[target])

    root = re.match(r"^(?:the\s+)?(square|cube) root of\s+(.+)$", t)
    if root:
        value = _safe_eval_expr(root.group(2))
        if value is not None and value >= 0:
            result = math.sqrt(value) if root.group(1) == "square" else value ** (1.0 / 3.0)
            return "The %s root of %s is %s." % (
                root.group(1), _fmt_number(value), _fmt_number(result))

    percent = re.search(r"(-?\d+(?:\.\d+)?)\s*(?:%|percent)\s+(?:of|off)\s+(-?\d+(?:\.\d+)?)", t)
    if percent:
        amount = float(percent.group(2))
        rate = float(percent.group(1))
        if "off" in percent.group(0):
            result = amount * (1.0 - rate / 100.0)
            return "%s percent off %s leaves %s." % (
                _fmt_number(rate), _fmt_number(amount), _fmt_number(result))
        result = amount * rate / 100.0
        return "%s percent of %s is %s." % (
            _fmt_number(rate), _fmt_number(amount), _fmt_number(result))

    # "5 feet 10 inches in cm"
    compound = re.match(
        r"^(-?\d+(?:\.\d+)?)\s*(?:feet|foot|ft)\s+(\d+(?:\.\d+)?)\s*(?:inches|inch|in)\s+"
        r"(?:into|to|in)\s+([a-z°/ ]+)$", t)
    if compound:
        target = _unit_info(compound.group(3))
        if target and target[0] == "length":
            meters = float(compound.group(1)) * 0.3048 + float(compound.group(2)) * 0.0254
            result = meters / target[1]
            return "%s feet %s inches is %s %s." % (
                _fmt_number(float(compound.group(1))), _fmt_number(float(compound.group(2))),
                _fmt_number(result), compound.group(3).strip())

    # "how many ounces in a pound" / "how many miles is 10 km"
    many = re.match(
        r"^how many ([a-z°/ ]+?)\s+(?:are\s+)?(?:in|is)\s+(?:a\s+|an\s+|one\s+)?"
        r"(-?\d+(?:\.\d+)?)?\s*([a-z°/ ]+?)$", t)
    if many:
        target = _unit_info(many.group(1))
        source = _unit_info(many.group(3))
        if target and source and target[0] == source[0]:
            amount = float(many.group(2)) if many.group(2) else 1.0
            result = amount * source[1] / target[1]
            if many.group(2):
                return "%s %s is %s %s." % (
                    _fmt_number(amount), many.group(3).strip(),
                    _fmt_number(result), many.group(1).strip())
            return "There are %s %s in a %s." % (
                _fmt_number(result), many.group(1).strip(), many.group(3).strip())

    # "10 km to miles" / "5 feet in cm"
    conversion = re.match(
        r"^(-?\d+(?:\.\d+)?)\s*([a-z°/ ]+?)\s+(?:into|to|in)\s+([a-z°/ ]+?)$", t)
    if conversion:
        source = _unit_info(conversion.group(2))
        target = _unit_info(conversion.group(3))
        if source and target and source[0] == target[0]:
            amount = float(conversion.group(1))
            result = amount * source[1] / target[1]
            return "%s %s is %s %s." % (
                _fmt_number(amount), conversion.group(2).strip(),
                _fmt_number(result), conversion.group(3).strip())

    # Plain arithmetic, including spoken words like "plus" and "divided by".
    t2 = t
    t2 = re.sub(r"\bplus\b", "+", t2)
    t2 = re.sub(r"\bminus\b", "-", t2)
    t2 = re.sub(r"\b(?:multiplied by|times)\b", "*", t2)
    t2 = re.sub(r"\bdivided by\b", "/", t2)
    t2 = re.sub(r"\bover\b", "/", t2)
    t2 = re.sub(r"\bto the power of\b", "**", t2)
    t2 = re.sub(r"\bsquared\b", "**2", t2)
    t2 = re.sub(r"\bcubed\b", "**3", t2)
    t2 = re.sub(r"\b(?:what(?:'s| is)|whats|equals?)\b", "", t2).strip()
    if re.search(r"\d", t2) and re.search(
            r"[+\-*/%^]|\b(?:sqrt|abs|round|sin|cos|tan|log|log10|exp|floor|ceil)\b", t2):
        result = _safe_eval_expr(t2)
        if result is not None:
            cleaned = re.sub(r"\s+", " ", t2).strip()
            return "%s is %s." % (cleaned, _fmt_number(result))
    return None


def dictionary_answer(word):
    """Look a word up in the free dictionary API. None when unavailable."""
    q = str(word).strip().lower()
    q = re.sub(r"^(?:the word|the meaning of|a|an|the)\s+", "", q)
    q = re.sub(r"\s+(?:mean|means|meaning)$", "", q).strip(" ?.!\"'")
    if not q or len(q) > 60:
        return None
    try:
        req = urllib.request.Request(
            DICTIONARY_URL + quote(q), headers={"User-Agent": "ApexAssistant/1.0"}
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        if not isinstance(data, list) or not data:
            return None
        entry = data[0]
        display = str(entry.get("word") or q)
        for meaning in entry.get("meanings") or []:
            part = str(meaning.get("partOfSpeech") or "").strip()
            for definition in meaning.get("definitions") or []:
                text = str(definition.get("definition") or "").strip()
                if text:
                    label = "%s (%s)" % (display.capitalize(), part) if part else display.capitalize()
                    return "%s: %s" % (label, text)
    except Exception:
        return None
    return None


def free_brain(question, cfg, ctx=None, force_refresh=False):
    """Ask a free, keyless OpenAI-compatible model. Returns None on any failure."""
    global _FREE_BRAIN_BLOCKED_UNTIL, _FREE_BRAIN_WARNED
    if not cfg.get("free_brain", True):
        return None
    if time.time() < _FREE_BRAIN_BLOCKED_UNTIL:
        return None
    q = re.sub(r"\s+", " ", str(question)).strip()
    if not q:
        return None
    detail = str(cfg.get("answer_detail", "balanced") or "balanced").lower()
    cache_key = (q.lower(), detail)
    if not force_refresh and cache_key in FREE_BRAIN_CACHE:
        return FREE_BRAIN_CACHE[cache_key]

    system = chat_system_prompt(cfg)
    name = (cfg.get("user_name") or "").strip()
    if name:
        system += " The user's name is %s." % name
    city = (cfg.get("home_city") or "").strip()
    if city:
        system += " They live in %s." % city
    kctx = _knowledge_inject(cfg)
    if kctx:
        system += " " + kctx
        system += " Use this knowledge when it is relevant to the user's question."
    messages = [{"role": "system", "content": system}]
    if ctx:
        for role, content in (ctx.get("brain_history") or [])[-6:]:
            messages.append({"role": role, "content": str(content)[:600]})
    messages.append({"role": "user", "content": q})

    body = json.dumps({
        "model": "openai-fast",
        "messages": messages,
        "max_tokens": 800 if detail == "detailed" else 320,
        "temperature": 0.6,
        "reasoning_effort": "low",
    }).encode("utf-8")
    req = urllib.request.Request(
        FREE_BRAIN_URL,
        data=body,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=60 if detail == "detailed" else 30) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        choices = data.get("choices") or []
        content = ""
        if choices:
            content = str((choices[0].get("message") or {}).get("content") or "").strip()
        if not content:
            return None
        content = re.sub(r"```.*?```", "", content, flags=re.DOTALL)
        content = re.sub(r"[*_#`>]+", "", content)
        content = re.sub(r"[ \t]+", " ", content).strip()
        content = re.sub(r"\n{3,}", "\n\n", content)
        content = re.sub(r"^(?:Apex|Assistant)\s*:\s*", "", content, flags=re.IGNORECASE).strip()
        if not content:
            return None
        limit = 2400 if detail == "detailed" else 800
        if len(content) > limit:
            cut = content[:limit].rsplit(" ", 1)[0]
            content = cut.rstrip(" ,;:") + "."
        FREE_BRAIN_CACHE[cache_key] = content
        if len(FREE_BRAIN_CACHE) > 120:
            for stale in list(FREE_BRAIN_CACHE)[:20]:
                FREE_BRAIN_CACHE.pop(stale, None)
        if ctx is not None:
            history = list(ctx.get("brain_history") or [])
            history.extend([("user", q), ("assistant", content)])
            ctx["brain_history"] = history[-8:]
        return content
    except Exception as exc:
        _FREE_BRAIN_BLOCKED_UNTIL = time.time() + 90.0
        if not _FREE_BRAIN_WARNED:
            _FREE_BRAIN_WARNED = True
            print(dim("  (free brain unreachable: %s - using built-in answers)" % str(exc)[:100]))
        return None


DEEP_PARSE_INTENTS = {
    "open", "close", "search", "youtube", "screenshot", "note", "read_notes",
    "find_file", "read_file", "diagnose", "processes", "sysinfo", "lock",
    "clipboard", "clipboard_last", "command", "weather", "time", "date",
    "answer", "explain", "define", "math", "chat", "set_name", "get_name",
    "set_city", "get_city", "greeting", "howareyou", "thanks", "bye", "joke",
    "confirm", "deny", "help", "identity", "create", "unknown",
}

DEEP_PARSE_SYSTEM = (
    "You are Apex\'s deep understanding layer - you understand ANYTHING the user says. "
    "The user speaks casually on a Windows PC: words get dropped, verbs are implied, pronouns "
    "point at earlier turns, meaning is indirect. Figure out what they actually want. Resolve "
    "\'it\', \'that\', \'the one we were talking about\' using recent context. Handle typos, slang, "
    "corrections, multi-part sentences, abstract requests, open-ended questions. "
    "\nIf the user wants a PC ACTION (open app, search, type, save, screenshot, etc.), return "
    "that action as the intent. If they want INFORMATION or are chatting, return intent as \'chat\' "
    "and write the full helpful answer in \'answer\' - be conversational, thoughtful, useful like "
    "a knowledgeable friend. Ask ONE short clarifying question only if genuinely ambiguous. "
    "\nAllowed intents: open, close, search, youtube, screenshot, note, read_notes, find_file, "
    "read_file, diagnose, processes, sysinfo, lock, clipboard, clipboard_last, command, weather, "
    "time, date, answer, explain, define, math, chat, set_name, get_name, set_city, get_city, "
    "greeting, howareyou, thanks, bye, joke, confirm, deny, help, identity, create, unknown. "
    "\nFor multi-step requests, return FIRST step as intent, put remaining plan in \'answer\'. "
    "\nReturn ONLY compact JSON: {\"intent\":\"...\",\"arg\":\"...\",\"answer\":\"...\"}. "
    "\'arg\' is the target/query/command or empty. \'answer\' is your spoken response for chat/info "
    "intents, or confirmation for actions. No prose, no markdown, no code fences."
)
def deep_parse(text, cfg, ctx=None):
    """Semantically understand an utterance. Returns (intent, arg, answer) dict or None."""
    global _FREE_BRAIN_BLOCKED_UNTIL, _FREE_BRAIN_WARNED
    if not cfg.get("free_brain", True) or time.time() < _FREE_BRAIN_BLOCKED_UNTIL:
        return None
    q = re.sub(r"\s+", " ", str(text)).strip()
    if not q:
        return None
    key = "intent:" + q.lower()
    cached = FREE_BRAIN_CACHE.get(key)
    if isinstance(cached, dict):
        return cached
    if isinstance(cached, str):
        parsed = _parse_json_object(cached)
        if parsed:
            FREE_BRAIN_CACHE[key] = parsed
            return parsed

    messages = [{"role": "system", "content": DEEP_PARSE_SYSTEM}]
    if ctx:
        for role, content in (ctx.get("brain_history") or [])[-4:]:
            messages.append({"role": role, "content": str(content)[:400]})
        hints = []
        if ctx.get("last_app"):
            hints.append("last app: %s" % ctx["last_app"])
        if ctx.get("last_query"):
            hints.append("last query: %s" % ctx["last_query"])
        if ctx.get("last_topic"):
            hints.append("last topic: %s" % ctx["last_topic"])
        if ctx.get("last_action"):
            hints.append("last action: %s" % str(ctx["last_action"]))
        if hints:
            messages.append({"role": "system", "content": "Recent context: " + "; ".join(hints)})
    messages.append({"role": "user", "content": q})

    body = json.dumps({
        "model": "openai-fast",
        "messages": messages,
        "max_tokens": 400,
        "temperature": 0.2,
        "reasoning_effort": "low",
    }).encode("utf-8")
    req = urllib.request.Request(
        FREE_BRAIN_URL,
        data=body,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "ApexAssistant/1.0 (Windows desktop assistant)",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        choices = data.get("choices") or []
        content = ""
        if choices:
            content = str((choices[0].get("message") or {}).get("content") or "").strip()
        parsed = _parse_json_object(content)
        if not parsed:
            return None
        intent = str(parsed.get("intent") or "").strip().lower()
        if intent not in DEEP_PARSE_INTENTS:
            intent = "unknown"
        result = {
            "intent": intent,
            "arg": re.sub(r"\s+", " ", str(parsed.get("arg") or "")).strip()[:300],
            "answer": re.sub(r"\s+", " ", str(parsed.get("answer") or "")).strip()[:600],
        }
        FREE_BRAIN_CACHE[key] = result
        if len(FREE_BRAIN_CACHE) > 120:
            for stale in list(FREE_BRAIN_CACHE)[:20]:
                FREE_BRAIN_CACHE.pop(stale, None)
        return result
    except Exception as exc:
        _FREE_BRAIN_BLOCKED_UNTIL = time.time() + 90.0
        if not _FREE_BRAIN_WARNED:
            _FREE_BRAIN_WARNED = True
            print(dim("  (deep understanding unreachable: %s - using built-in parser)" % str(exc)[:100]))
        return None


def _smart_answer(question, cfg, ctx=None):
    """Try the free online brain, then fall back to instant web answers."""
    reply = free_brain(question, cfg, ctx)
    if reply:
        return reply
    return web_answer(question)



def youtube_search(query):
    q = str(query).strip()
    if not q:
        return False, "What should I play?"
    import webbrowser
    webbrowser.open("https://www.youtube.com/results?search_query=" + quote(q))
    return True, "Pulling up YouTube for '%s'." % q


def take_screenshot():
    shots = Path.home() / "Pictures" / "Apex Screenshots"
    try:
        shots.mkdir(parents=True, exist_ok=True)
    except Exception as exc:
        return False, "Couldn't create a screenshots folder (%s)." % exc
    path = shots / ("shot_" + datetime.datetime.now().strftime("%Y%m%d_%H%M%S") + ".png")
    ps = (
        "Add-Type -AssemblyName System.Windows.Forms;"
        "Add-Type -AssemblyName System.Drawing;"
        "$s=[System.Windows.Forms.SystemInformation]::VirtualScreen;"
        "$b=New-Object System.Drawing.Bitmap $s.Width,$s.Height;"
        "$g=[System.Drawing.Graphics]::FromImage($b);"
        "$g.CopyFromScreen($s.X,$s.Y,0,0,$b.Size);"
        "$b.Save('%s',[System.Drawing.Imaging.ImageFormat]::Png);"
        "$g.Dispose();$b.Dispose()" % str(path).replace("'", "''")
    )
    try:
        result = subprocess.run(
            ["powershell", "-NoProfile", "-Command", ps],
            capture_output=True,
            text=True,
            timeout=30,
            **_no_window_kwargs()
        )
        if path.exists():
            return True, "Screenshot saved to %s" % path
        return False, "Screenshot failed (%s)." % (result.stderr.strip()[:200] or "unknown error")
    except Exception as exc:
        return False, "Screenshot failed (%s)." % exc


def clipboard_copy(text):
    try:
        subprocess.run(
            ["powershell", "-NoProfile", "-Command", "$input | Set-Clipboard"],
            input=str(text),
            text=True,
            capture_output=True,
            timeout=20,
            **_no_window_kwargs()
        )
        return True, "Copied to the clipboard."
    except Exception as exc:
        return False, "Couldn't reach the clipboard (%s)." % exc


def clipboard_paste():
    """Read text from the Windows clipboard. Returns (ok, text_or_message)."""
    try:
        result = subprocess.run(
            ["powershell", "-NoProfile", "-Command", "Get-Clipboard -Raw"],
            capture_output=True, text=True, timeout=20,
            **_no_window_kwargs()
        )
        if result.returncode != 0:
            return False, "Couldn't read the clipboard."
        text = result.stdout
        if not text.strip():
            return False, "The clipboard is empty."
        return True, text
    except Exception as exc:
        return False, "Couldn't reach the clipboard (%s)." % exc


def lock_pc():
    try:
        ctypes.windll.user32.LockWorkStation()
        return True, "Locking the machine."
    except Exception as exc:
        return False, "Couldn't lock it (%s)." % exc


def system_info():
    try:
        total_gb = avail_gb = None
        class MEMORYSTATUSEX(ctypes.Structure):
            _fields_ = [
                ("dwLength", ctypes.c_ulong),
                ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong),
                ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong),
                ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong),
                ("ullAvailVirtual", ctypes.c_ulonglong),
                ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
            ]
        status = MEMORYSTATUSEX()
        status.dwLength = ctypes.sizeof(MEMORYSTATUSEX)
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status))
        total_gb = status.ullTotalPhys / (1024 ** 3)
        avail_gb = status.ullAvailPhys / (1024 ** 3)
    except Exception:
        pass

    parts = [
        "%s %s" % (platform.system(), platform.release()),
        "machine: %s" % platform.machine(),
        "%d CPU cores" % (os.cpu_count() or 0),
    ]
    if total_gb:
        parts.append("%.1f GB RAM (%.1f GB free)" % (total_gb, avail_gb or 0))
    try:
        usage = shutil.disk_usage("C:\\")
        parts.append("C: %.0f GB free of %.0f GB" % (usage.free / (1024 ** 3), usage.total / (1024 ** 3)))
    except Exception:
        pass
    return True, " | ".join(parts)


def run_command(command):
    cmd = str(command).strip()
    if not cmd:
        return False, "I need a command to run."
    return True, cmd  # execution + confirmation handled by run_tool / offline handler


def type_text(text):
    try:
        import pyautogui  # type: ignore
    except Exception:
        if _type_text_now(str(text)):
            return True, "Typed that for you."
        return False, "Couldn't type that."
    try:
        time.sleep(0.35)
        pyautogui.typewrite(str(text), interval=0.02)
        return True, "Typed that for you."
    except Exception as exc:
        return False, "Couldn't type that (%s)." % exc


# --------------------------------------------------------------------------
# Problem-solving helpers: file search, process list, app diagnosis
# --------------------------------------------------------------------------


def _start_menu_catalog():
    """Every Start Menu shortcut, indexed by normalized name. Cached once."""
    global _START_MENU_CATALOG
    if _START_MENU_CATALOG is not None:
        return _START_MENU_CATALOG
    roots = [
        Path(os.environ.get("APPDATA", "")) / "Microsoft/Windows/Start Menu/Programs",
        Path("C:/ProgramData/Microsoft/Windows/Start Menu/Programs"),
    ]
    catalog = {}
    skip = ("uninstall", "readme", "release notes", "website", "documentation",
            "help", "license", "changelog", "what's new", "whats new")
    for root in roots:
        if not root.exists():
            continue
        try:
            for shortcut in root.glob("**/*.lnk"):
                stem = shortcut.stem.strip()
                key = normalize_key(stem)
                if not key or any(word in key for word in skip):
                    continue
                if key not in catalog:
                    catalog[key] = shortcut
        except Exception:
            continue
    _START_MENU_CATALOG = catalog
    return catalog


def _start_menu_hits(name):
    """Find Start Menu shortcuts matching a name - the best fuzzy app lookup on Windows."""
    needle = normalize_key(name)
    if not needle:
        return []
    if needle in _START_MENU_CACHE:
        return list(_START_MENU_CACHE[needle])
    catalog = _start_menu_catalog()
    word_hit = re.compile(r"\b%s\b" % re.escape(needle))
    allow_prefix = len(needle) > 2
    hits = [(path.stem, path) for key, path in catalog.items()
            if (allow_prefix and key.startswith(needle)) or word_hit.search(key)]
    if not hits:
        words = [word for word in needle.split() if len(word) > 2]
        scored = []
        for key, path in catalog.items():
            score = difflib.SequenceMatcher(None, needle, key).ratio()
            if words and all(word in key for word in words):
                score = max(score, 0.9)
            if score >= 0.8:
                scored.append((score, path.stem, path))
        scored.sort(key=lambda item: (-item[0], len(item[1])))
        hits = [(stem, path) for _score, stem, path in scored[:12]]
    else:
        hits.sort(key=lambda item: len(item[0]))
    results = [path for _stem, path in hits][:12]
    _START_MENU_CACHE[needle] = results
    return list(results)


def find_file(name):
    needle = str(name).strip().strip('"').strip("'")
    if not needle:
        return False, "What file am I looking for?"
    roots = [
        Path.home() / "Desktop",
        Path.home() / "Documents",
        Path.home() / "Downloads",
        Path.home() / "Pictures",
        Path.home(),
    ]
    matches, seen = [], set()
    scanned = 0
    deadline = time.time() + 6.0
    skip = ("node_modules", "__pycache__", "AppData", "Windows",
            "Program Files", "Program Files (x86)", "venv", ".git")
    for root in roots:
        if not root.exists() or time.time() > deadline or len(matches) >= 10:
            continue
        for dirpath, dirnames, filenames in os.walk(str(root)):
            if time.time() > deadline or len(matches) >= 10:
                break
            dirnames[:] = [d for d in dirnames if not d.startswith(".") and d not in skip]
            try:
                depth = len(Path(dirpath).relative_to(root).parts)
            except Exception:
                depth = 0
            if depth >= 4:
                dirnames[:] = []
            for fname in filenames:
                scanned += 1
                if needle.lower() in fname.lower():
                    full = Path(dirpath) / fname
                    key = str(full).lower()
                    if key not in seen:
                        seen.add(key)
                        matches.append(full)
                        if len(matches) >= 10:
                            break
    if not matches:
        return False, "No file matching '%s' in your usual folders (checked %d files)." % (needle, scanned)
    listing = "\n".join("  " + str(m) for m in matches[:10])
    return True, "Found %d match(es):\n%s" % (len(matches), listing)


def running_processes(limit=8):
    try:
        import csv
        import io
        result = subprocess.run(
            ["tasklist", "/fo", "csv", "/nh"],
            capture_output=True, text=True, timeout=20, **_no_window_kwargs()
        )
        if result.returncode != 0:
            return False, "Couldn't list processes."
        rows = []
        for row in csv.reader(io.StringIO(result.stdout or "")):
            if len(row) < 5:
                continue
            mem_text = row[4].replace(",", "").replace("K", "").replace("k", "").strip()
            try:
                mem = int(mem_text)
            except Exception:
                mem = 0
            rows.append((mem, row[0]))
        rows.sort(reverse=True)
        top = ["  %s - %.0f MB" % (name, mem / 1024.0) for mem, name in rows[:limit]]
        return True, "Top memory users:\n" + "\n".join(top)
    except Exception as exc:
        return False, "Couldn't list processes (%s)." % exc


def _app_paths_registry(exe):
    if not exe.lower().endswith(".exe"):
        exe += ".exe"
    for hive in ("HKLM", "HKCU"):
        try:
            result = subprocess.run(
                ["reg", "query", r"%s\SOFTWARE\Microsoft\Windows\CurrentVersion\App Paths\%s" % (hive, exe), "/ve"],
                capture_output=True, text=True, timeout=10, **_no_window_kwargs()
            )
            if result.returncode == 0:
                for line in (result.stdout or "").splitlines():
                    if "REG_SZ" in line:
                        return line.split("REG_SZ", 1)[1].strip()
        except Exception:
            continue
    return None


def diagnose_app(name):
    raw = str(name).strip()
    key = normalize_key(raw)
    lines = []

    resolvers = {
        "roblox studio": find_roblox_studio,
        "studio": find_roblox_studio,
        "blender": find_blender,
    }
    resolver_key = key if key in resolvers else _fuzzy_key(key, resolvers)
    if resolver_key:
        found = resolvers[resolver_key]()
        if found:
            return True, "%s is installed at %s." % (raw.title(), found)
        return False, "%s isn't installed in the usual spot." % raw.title()

    app_key = key if key in APPS else _fuzzy_key(key, APPS)
    if app_key:
        target, label = APPS[app_key]
        lines.append("%s is in my app list (launch target: %s)." % (label, target))
        if target.endswith(":") or target.startswith(("http://", "https://")):
            lines.append("It opens through a Windows protocol, so there's no exe to check. "
                         "If nothing happened, the app probably isn't installed.")
            return True, "\n".join(lines)
        found = shutil.which(target)
        if found:
            lines.append("Exe on PATH: %s" % found)
        reg = _app_paths_registry(target)
        if reg:
            lines.append("Registered with Windows at: %s" % reg)
        if not found and not reg:
            lines.append("Not on PATH and not in the Windows App Paths registry - "
                         "it may be installed somewhere non-standard.")
        return True, "\n".join(lines)

    found = shutil.which(key)
    if found:
        return True, "%s is on PATH: %s" % (key, found)

    shortcuts = _start_menu_hits(key)
    if shortcuts:
        return True, "Found Start Menu shortcut(s): %s" % ", ".join(s.stem for s in shortcuts[:3])

    return False, ("I can't find '%s': not in my app list, not on PATH, no Start Menu shortcut. "
                   "What's the exact exe name?" % raw)


# Friendly names -> Windows process image names. Add your own freely.
PROCESS_NAMES = {
    "chrome": ["chrome.exe"],
    "google chrome": ["chrome.exe"],
    "edge": ["msedge.exe"],
    "microsoft edge": ["msedge.exe"],
    "firefox": ["firefox.exe"],
    "notepad": ["notepad.exe"],
    "notepad++": ["notepad++.exe"],
    "calculator": ["CalculatorApp.exe", "Calculator.exe", "calc.exe"],
    "calc": ["CalculatorApp.exe", "Calculator.exe", "calc.exe"],
    "paint": ["mspaint.exe"],
    "word": ["WINWORD.EXE"],
    "excel": ["EXCEL.EXE"],
    "powerpoint": ["POWERPNT.EXE"],
    "explorer": ["explorer.exe"],
    "file explorer": ["explorer.exe"],
    "cmd": ["cmd.exe"],
    "command prompt": ["cmd.exe"],
    "powershell": ["powershell.exe", "pwsh.exe"],
    "terminal": ["WindowsTerminal.exe"],
    "task manager": ["Taskmgr.exe"],
    "spotify": ["Spotify.exe"],
    "discord": ["Discord.exe"],
    "steam": ["steam.exe", "steamwebhelper.exe"],
    "vs code": ["Code.exe"],
    "vscode": ["Code.exe"],
    "code": ["Code.exe"],
    "visual studio code": ["Code.exe"],
    "roblox studio": ["RobloxStudioBeta.exe"],
    "studio": ["RobloxStudioBeta.exe"],
    "blender": ["blender.exe"],
    "camera": ["WindowsCamera.exe"],
    "photos": ["Microsoft.Photos.exe", "PhotosApp.exe"],
    "xbox": ["XboxPcApp.exe"],
    "mail": ["HxOutlook.exe"],
    "wordpad": ["wordpad.exe"],
    "teams": ["Teams.exe", "ms-teams.exe"],
    "zoom": ["Zoom.exe"],
    "obs": ["obs64.exe"],
    "obs studio": ["obs64.exe"],
}


# --------------------------------------------------------------------------
# App tasks: open any app by name, then act inside its window
# --------------------------------------------------------------------------

BROWSER_PROCESSES = {
    "chrome.exe": "chrome", "msedge.exe": "msedge", "firefox.exe": "firefox",
    "brave.exe": "brave", "opera.exe": "opera", "vivaldi.exe": "vivaldi",
    "chromium.exe": "chromium", "iexplore.exe": "iexplore",
}

SITE_SEARCH_URLS = {
    "youtube": "https://www.youtube.com/results?search_query=%s",
    "google": "https://www.google.com/search?q=%s",
    "github": "https://github.com/search?q=%s",
    "reddit": "https://www.reddit.com/search/?q=%s",
    "amazon": "https://www.amazon.com/s?k=%s",
    "stack overflow": "https://stackoverflow.com/search?q=%s",
    "stackoverflow": "https://stackoverflow.com/search?q=%s",
    "twitter": "https://x.com/search?q=%s",
    "x": "https://x.com/search?q=%s",
    "chatgpt": "https://chatgpt.com/?q=%s",
    "chat gpt": "https://chatgpt.com/?q=%s",
    "claude": "https://claude.ai/new?q=%s",
    "gmail": "https://www.google.com/search?q=%s",
    "netflix": "https://www.netflix.com/search?q=%s",
    "twitch": "https://www.twitch.tv/search?term=%s",
}

APP_TASK_SHORTCUTS = {
    "new tab": ["ctrl", "t"],
    "open a new tab": ["ctrl", "t"],
    "open new tab": ["ctrl", "t"],
    "close tab": ["ctrl", "w"],
    "close this tab": ["ctrl", "w"],
    "reopen tab": ["ctrl", "shift", "t"],
    "reopen the tab": ["ctrl", "shift", "t"],
    "next tab": ["ctrl", "tab"],
    "previous tab": ["ctrl", "shift", "tab"],
    "last tab": ["ctrl", "shift", "tab"],
    "refresh": ["ctrl", "r"],
    "reload": ["ctrl", "r"],
    "refresh page": ["ctrl", "r"],
    "reload page": ["ctrl", "r"],
    "save": ["ctrl", "s"],
    "save file": ["ctrl", "s"],
    "save the file": ["ctrl", "s"],
    "save it": ["ctrl", "s"],
    "select all": ["ctrl", "a"],
    "copy": ["ctrl", "c"],
    "copy that": ["ctrl", "c"],
    "paste": ["ctrl", "v"],
    "paste that": ["ctrl", "v"],
    "cut": ["ctrl", "x"],
    "undo": ["ctrl", "z"],
    "redo": ["ctrl", "y"],
    "find": ["ctrl", "f"],
    "print": ["ctrl", "p"],
    "new window": ["ctrl", "n"],
    "new file": ["ctrl", "n"],
    "close window": ["alt", "f4"],
    "fullscreen": ["f11"],
    "full screen": ["f11"],
    "dev tools": ["f12"],
    "developer tools": ["f12"],
    "zoom in": ["ctrl", "+"],
    "zoom out": ["ctrl", "-"],
    "reset zoom": ["ctrl", "0"],
    "go back": ["alt", "left"],
    "go forward": ["alt", "right"],
    "maximize": ["win", "up"],
    "minimize": ["win", "down"],
    "switch app": ["alt", "tab"],
    "switch": ["alt", "tab"],
    "next app": ["alt", "tab"],
}

APP_TASK_SIGNAL = re.compile(
    r"\b(?:type|write|enter|fill|put|send|say|ask|prompt|search|google|look|find|"
    r"browse|play|listen|watch|queue|open|go|goto|visit|navigate|load|run|execute|"
    r"save|press|hit|tap|refresh|reload|scroll|zoom|copy|paste|cut|undo|redo|select|"
    r"new|close|next|previous|skip|pause|resume|stop|mute|volume|fullscreen|"
    r"wait|switch|paste|copy|select)\b",
    re.IGNORECASE,
)

APP_TASK_MEDIA_WORDS = (
    "spotify", "vlc", "media player", "windows media player", "itunes", "musicbee",
    "foobar", "groove", "amazon music", "youtube music", "winamp", "mpv",
)

APP_TASK_TERMINAL_WORDS = (
    "cmd", "command prompt", "powershell", "pwsh", "terminal", "windows terminal",
    "conhost", "wt",
)

_VK = {
    "ctrl": 0x11, "control": 0x11, "alt": 0x12, "option": 0x12,
    "shift": 0x10, "win": 0x5B, "windows": 0x5B,
    "enter": 0x0D, "return": 0x0D, "tab": 0x09, "escape": 0x1B, "esc": 0x1B,
    "space": 0x20, "backspace": 0x08, "delete": 0x2E, "insert": 0x2D,
    "home": 0x24, "end": 0x23, "pageup": 0x21, "pagedown": 0x22,
    "page up": 0x21, "page down": 0x22,
    "left": 0x25, "up": 0x26, "right": 0x27, "down": 0x28,
    "plus": 0xBB, "+": 0xBB, "minus": 0xBD, "-": 0xBD,
    "f1": 0x70, "f2": 0x71, "f3": 0x72, "f4": 0x73, "f5": 0x74,
    "f6": 0x75, "f7": 0x76, "f8": 0x77, "f9": 0x78, "f10": 0x79,
    "f11": 0x7A, "f12": 0x7B,
}

_MEDIA_VK = {
    "playpause": 0xB3, "pause": 0xB3, "play": 0xB3, "resume": 0xB3,
    "next": 0xB0, "skip": 0xB0, "previous": 0xB1, "prev": 0xB1, "back": 0xB1,
    "stop": 0xB2, "mute": 0xAD, "volumeup": 0xAF, "volumedown": 0xAE,
}

KEYEVENTF_KEYUP = 0x0002
KEYEVENTF_UNICODE = 0x0004


class _KEYBDINPUT(ctypes.Structure):
    _fields_ = [
        ("wVk", ctypes.c_ushort), ("wScan", ctypes.c_ushort),
        ("dwFlags", ctypes.c_ulong), ("time", ctypes.c_ulong),
        ("dwExtraInfo", ctypes.c_void_p),
    ]


class _MOUSEINPUT(ctypes.Structure):
    _fields_ = [
        ("dx", ctypes.c_long), ("dy", ctypes.c_long),
        ("mouseData", ctypes.c_ulong), ("dwFlags", ctypes.c_ulong),
        ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.c_void_p),
    ]


class _HARDWAREINPUT(ctypes.Structure):
    _fields_ = [
        ("uMsg", ctypes.c_ulong), ("wParamL", ctypes.c_ushort),
        ("wParamH", ctypes.c_ushort),
    ]


class _INPUTUNION(ctypes.Union):
    _fields_ = [("ki", _KEYBDINPUT), ("mi", _MOUSEINPUT), ("hi", _HARDWAREINPUT)]


class _INPUT(ctypes.Structure):
    _fields_ = [("type", ctypes.c_ulong), ("union", _INPUTUNION)]


def _user32():
    return ctypes.windll.user32


def _kernel32():
    return ctypes.windll.kernel32


def _window_process_name(hwnd):
    """Executable name behind a window, or '' when Windows won't tell us."""
    try:
        user32 = _user32()
        kernel32 = _kernel32()
        pid = ctypes.c_ulong()
        user32.GetWindowThreadProcessId.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        if not pid.value:
            return ""
        kernel32.OpenProcess.restype = ctypes.c_void_p
        kernel32.OpenProcess.argtypes = [ctypes.c_uint32, ctypes.c_bool, ctypes.c_uint32]
        handle = kernel32.OpenProcess(0x1000, False, pid.value)  # QUERY_LIMITED_INFORMATION
        if not handle:
            return ""
        try:
            kernel32.QueryFullProcessImageNameW.argtypes = [
                ctypes.c_void_p, ctypes.c_uint32, ctypes.c_wchar_p,
                ctypes.POINTER(ctypes.c_ulong),
            ]
            buffer = ctypes.create_unicode_buffer(1024)
            size = ctypes.c_ulong(1024)
            if kernel32.QueryFullProcessImageNameW(handle, 0, buffer, ctypes.byref(size)):
                return Path(buffer.value).name
        finally:
            kernel32.CloseHandle.argtypes = [ctypes.c_void_p]
            kernel32.CloseHandle(handle)
    except Exception:
        pass
    return ""


def _visible_windows():
    """Visible top-level windows as (hwnd, title, exe). Newest/topmost first."""
    if os.name != "nt":
        return []
    try:
        user32 = _user32()
        windows = []
        console = 0
        try:
            user32.GetConsoleWindow.restype = ctypes.c_void_p
            console = int(user32.GetConsoleWindow() or 0)
        except Exception:
            console = 0

        user32.IsWindowVisible.argtypes = [ctypes.c_void_p]
        user32.GetWindowTextLengthW.argtypes = [ctypes.c_void_p]
        user32.GetWindowTextLengthW.restype = ctypes.c_int
        user32.GetWindowTextW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_int]
        user32.GetWindowLongW.argtypes = [ctypes.c_void_p, ctypes.c_int]
        user32.GetWindowLongW.restype = ctypes.c_long

        callback_type = ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)

        def _collect(hwnd, _lparam):
            try:
                hwnd_int = int(hwnd or 0)
                if not hwnd_int or hwnd_int == console:
                    return True
                if not user32.IsWindowVisible(hwnd):
                    return True
                length = user32.GetWindowTextLengthW(hwnd)
                if length <= 0:
                    return True
                buffer = ctypes.create_unicode_buffer(length + 1)
                user32.GetWindowTextW(hwnd, buffer, length + 1)
                title = buffer.value.strip()
                if not title:
                    return True
                lowered = title.lower()
                if lowered in ("program manager", "default ime", "msctfime ui"):
                    return True
                exstyle = user32.GetWindowLongW(hwnd, -20)  # GWL_EXSTYLE
                if exstyle & 0x00000080:  # WS_EX_TOOLWINDOW
                    return True
                exe = _window_process_name(hwnd)
                exe_stem = Path(exe).stem.lower() if exe else ""
                if "apex" in lowered and exe_stem in (
                        "windowsterminal", "cmd", "powershell", "pwsh", "conhost",
                        "openconsole", "python", "pythonw", "py"):
                    return True
                windows.append((hwnd_int, title, exe))
            except Exception:
                pass
            return True

        user32.EnumWindows(callback_type(_collect), 0)
        return windows
    except Exception:
        return []


def _window_in_foreground(hwnd):
    if not hwnd or os.name != "nt":
        return False
    try:
        user32 = _user32()
        user32.GetForegroundWindow.restype = ctypes.c_void_p
        user32.GetAncestor.argtypes = [ctypes.c_void_p, ctypes.c_uint]
        user32.GetAncestor.restype = ctypes.c_void_p
        fg = int(user32.GetForegroundWindow() or 0)
        if fg == hwnd:
            return True
        root = int(user32.GetAncestor(fg, 2) or 0) if fg else 0  # GA_ROOT
        return root == hwnd
    except Exception:
        return False


def _activate_hwnd(hwnd):
    """Bring a window to the front and confirm it actually got focus."""
    if not hwnd or os.name != "nt":
        return False
    try:
        user32 = _user32()
        user32.IsIconic.argtypes = [ctypes.c_void_p]
        user32.ShowWindow.argtypes = [ctypes.c_void_p, ctypes.c_int]
        user32.SetForegroundWindow.argtypes = [ctypes.c_void_p]
        user32.BringWindowToTop.argtypes = [ctypes.c_void_p]
        user32.SetFocus.argtypes = [ctypes.c_void_p]
        user32.AttachThreadInput.argtypes = [ctypes.c_ulong, ctypes.c_ulong, ctypes.c_bool]
        user32.GetForegroundWindow.restype = ctypes.c_void_p
        user32.GetWindowThreadProcessId.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        user32.GetWindowThreadProcessId.restype = ctypes.c_ulong
        if _window_in_foreground(hwnd):
            return True
        if user32.IsIconic(hwnd):
            user32.ShowWindow(hwnd, 9)  # SW_RESTORE
        fg = int(user32.GetForegroundWindow() or 0)
        target_tid = int(user32.GetWindowThreadProcessId(hwnd, None) or 0)
        fg_tid = int(user32.GetWindowThreadProcessId(fg, None) or 0) if fg else 0
        attached = False
        if fg_tid and target_tid and fg_tid != target_tid:
            try:
                attached = bool(user32.AttachThreadInput(fg_tid, target_tid, True))
            except Exception:
                attached = False
        try:
            user32.BringWindowToTop(hwnd)
            user32.ShowWindow(hwnd, 5)  # SW_SHOW
            user32.SetForegroundWindow(hwnd)
            user32.SetFocus(hwnd)
        finally:
            if attached:
                try:
                    user32.AttachThreadInput(fg_tid, target_tid, False)
                except Exception:
                    pass
        time.sleep(0.25)
        if not _window_in_foreground(hwnd):
            # A quick Alt tap releases Windows' foreground lock in most cases.
            try:
                _send_key(0x12, up=False)
                _send_key(0x12, up=True)
                user32.SetForegroundWindow(hwnd)
                time.sleep(0.2)
            except Exception:
                pass
        return _window_in_foreground(hwnd)
    except Exception:
        return False


def _window_score(info, title, exe):
    exe_stem = Path(exe).stem.lower() if exe else ""
    title_lower = title.lower()
    hints = set()
    for base in (info.get("key"), info.get("label")):
        key = normalize_key(base or "")
        if not key:
            continue
        hints.add(key)
        for word in key.split():
            if len(word) >= 3:
                hints.add(word)
    for process in info.get("processes") or []:
        stem = Path(process).stem.lower()
        if stem:
            hints.add(stem)
    target = str(info.get("target") or "")
    if target and ":" not in target and "\\" not in target and "/" not in target:
        hints.add(Path(target).stem.lower())

    exe_score = title_score = 0.0
    for hint in hints:
        if len(hint) < 3:
            continue
        if exe_stem:
            if hint == exe_stem:
                exe_score = max(exe_score, 1.0)
            elif exe_stem.endswith(hint) or hint.endswith(exe_stem) or \
                    exe_stem.startswith(hint):
                exe_score = max(exe_score, 0.94)
            elif hint.startswith(exe_stem) and len(exe_stem) >= 3:
                exe_score = max(exe_score, 0.86)
        if hint in title_lower:
            title_score = max(title_score, 1.0)

    words = [word for word in re.split(r"\W+", normalize_key(info.get("key") or ""))
             if len(word) >= 3]
    if words:
        hits = sum(1 for word in words
                   if word in title_lower or (exe_stem and word in exe_stem))
        title_score = max(title_score, 0.9 * hits / len(words))
    return exe_score, title_score


def _activate_app(info, timeout=1.5):
    """Find an app's window, focus it, and return the hwnd (or None)."""
    if os.name != "nt":
        return None
    deadline = time.time() + max(0.2, float(timeout))
    while True:
        candidates = []
        for index, (hwnd, title, exe) in enumerate(_visible_windows()):
            exe_score, title_score = _window_score(info, title, exe)
            if exe_score >= 0.85 or title_score >= 0.9:
                score = exe_score * 0.7 + title_score * 0.3
                candidates.append((score, exe_score, index, hwnd))
        if candidates:
            exe_matches = [item for item in candidates if item[1] >= 0.85]
            pool = exe_matches or candidates
            pool.sort(key=lambda item: (-item[0], item[2]))
            hwnd = pool[0][3]
            if _activate_hwnd(hwnd):
                return hwnd
        if time.time() >= deadline:
            return None
        time.sleep(0.25)


def _app_processes(name):
    key = normalize_key(name)
    match = _fuzzy_key(key, PROCESS_NAMES) if key else None
    processes = list(PROCESS_NAMES.get(match, [])) if match else []
    for word in key.split():
        if word.endswith(".exe"):
            processes.append(word)
    return processes


def resolve_task_app(name):
    """Resolve any spoken app/site/folder name into something Apex can drive."""
    raw = str(name or "").strip().strip('"').strip("'")
    key = normalize_key(raw)
    if not key:
        return None

    if re.match(r"^https?://", raw, re.IGNORECASE):
        return {
            "kind": "site", "key": key, "label": "the web", "target": raw,
            "launch": raw, "url": raw, "processes": [], "browser": True,
        }

    special = {
        "roblox studio": find_roblox_studio,
        "roblox studio beta": find_roblox_studio,
        "studio": find_roblox_studio,
        "blender": find_blender,
    }
    if key in special:
        found = special[key]()
        if found:
            label = "Roblox Studio" if "roblox" in key or key == "studio" else "Blender"
            return {
                "kind": "app", "key": key, "label": label,
                "target": str(found), "launch": str(found),
                "processes": [found.name] + _app_processes(label),
                "browser": False,
            }

    kind, resolved = _fuzzy_open_target(key)
    if kind == "app":
        target, label = APPS[resolved]
        processes = _app_processes(resolved)
        if not processes:
            processes = _app_processes(label)
        return {
            "kind": "app", "key": resolved, "label": label,
            "target": target, "launch": target,
            "processes": processes,
            "browser": any(proc.lower() in BROWSER_PROCESSES for proc in processes)
                       or any(word in (resolved + " " + label).lower()
                              for word in ("chrome", "edge", "firefox", "brave", "opera", "vivaldi")),
        }
    if kind == "folder":
        path = FOLDERS[resolved]
        return {
            "kind": "folder", "key": resolved, "label": resolved.title(),
            "target": str(path), "launch": str(path), "processes": ["explorer.exe"],
            "browser": False,
        }
    if kind == "site":
        url = SITES[resolved]
        return {
            "kind": "site", "key": resolved, "label": resolved.title(),
            "target": url, "launch": url, "url": url, "processes": [],
            "browser": True,
        }

    shortcuts = _start_menu_hits(key)
    if shortcuts:
        shortcut = shortcuts[0]
        label = shortcut.stem
        return {
            "kind": "app", "key": normalize_key(label), "label": label,
            "target": str(shortcut), "launch": str(shortcut),
            "processes": [(label + ".exe")] + _app_processes(label),
            "browser": any(word in label.lower()
                           for word in ("chrome", "edge", "firefox", "brave", "opera", "vivaldi")),
        }

    found = shutil.which(key)
    if found:
        exe = Path(found).name
        return {
            "kind": "app", "key": normalize_key(Path(found).stem), "label": Path(found).stem.title(),
            "target": found, "launch": found, "processes": [exe],
            "browser": exe.lower() in BROWSER_PROCESSES,
        }

    expanded = Path(os.path.expandvars(os.path.expanduser(raw)))
    if _looks_like_path(raw) and expanded.exists():
        label = expanded.stem if expanded.is_file() else expanded.name
        return {
            "kind": "folder" if expanded.is_dir() else "app",
            "key": normalize_key(label), "label": label,
            "target": str(expanded), "launch": str(expanded),
            "processes": [], "browser": False,
        }

    if re.fullmatch(r"[a-z0-9][a-z0-9\-]*(\.[a-z0-9\-]+)+", key) and \
            not key.endswith((".exe", ".lnk", ".py")):
        url = "https://" + key
        return {
            "kind": "site", "key": key, "label": key, "target": url,
            "launch": url, "url": url, "processes": [], "browser": True,
        }
    return None


def _is_browser(info):
    if not info:
        return False
    text = " ".join([
        str(info.get("key") or ""), str(info.get("label") or ""),
        " ".join(info.get("processes") or []), str(info.get("target") or ""),
    ]).lower()
    return bool(info.get("browser")) or any(
        word in text for word in ("chrome", "msedge", "edge", "firefox", "brave",
                                  "opera", "vivaldi", "chromium"))


def _is_media_app(info):
    text = " ".join([str(info.get("key") or ""), str(info.get("label") or "")]).lower()
    return any(word in text for word in APP_TASK_MEDIA_WORDS)


def _is_text_app(info):
    text = " ".join([str(info.get("key") or ""), str(info.get("label") or "")]).lower()
    tokens = set(re.findall(r"[a-z0-9+]+", text))
    if tokens & {
        "notepad", "notepad++", "wordpad", "word", "code", "editor", "obsidian",
        "sublime", "writer", "notion", "docs", "scrivener",
    }:
        return True
    return any(phrase in text for phrase in (
        "visual studio code", "vs code", "text editor", "microsoft word",
    ))


def _is_terminal(info):
    text = " ".join([
        str(info.get("key") or ""), str(info.get("label") or ""),
        " ".join(info.get("processes") or []),
    ]).lower()
    return any(word in text for word in APP_TASK_TERMINAL_WORDS)


def _start_command(parts):
    """Launch a program with arguments through the Windows shell."""
    try:
        subprocess.Popen(
            ["cmd", "/c", "start", ""] + [str(part) for part in parts],
            stdout=DEVNULL, stderr=DEVNULL, **_no_window_kwargs()
        )
        return True, None
    except Exception as exc:
        return False, str(exc)


def _launch_info(info):
    if not info:
        return False, "I couldn't work out what to open."
    label = info.get("label") or info.get("key") or "it"
    kind = info.get("kind")
    target = info.get("target") or info.get("launch")
    try:
        if kind == "site":
            return open_url(target)
        if kind == "folder":
            os.startfile(str(target))  # type: ignore[attr-defined]
            return True, "Opened %s." % label
        if target and Path(str(target)).exists():
            os.startfile(str(target))  # type: ignore[attr-defined]
            return True, "%s is opening." % label
        ok, err = launch_target(str(target))
        if ok:
            return True, "%s is opening." % label
        return False, "Tried to open %s but Windows refused (%s)." % (label, err)
    except Exception as exc:
        return False, "Couldn't open %s (%s)." % (label, exc)


def _ensure_app_ready(info, cfg=None):
    """Focus the app, launching it if needed. Returns (ok, hwnd, message)."""
    label = info.get("label") or info.get("key") or "it"
    hwnd = _activate_app(info, timeout=1.2)
    if hwnd:
        return True, hwnd, ""
    ok, message = _launch_info(info)
    if not ok:
        return False, None, message
    wait = float((cfg or {}).get("app_task_wait", 8.0) or 8.0)
    hwnd = _activate_app(info, timeout=wait)
    if hwnd:
        return True, hwnd, message
    return False, None, (
        "I opened %s but couldn't bring its window to the front, so I didn't "
        "type anything." % label
    )


def _send_input(input_struct):
    try:
        user32 = _user32()
        user32.SendInput.argtypes = [ctypes.c_uint, ctypes.POINTER(_INPUT), ctypes.c_int]
        user32.SendInput.restype = ctypes.c_uint
        return bool(user32.SendInput(1, ctypes.byref(input_struct), ctypes.sizeof(_INPUT)))
    except Exception:
        return False


def _send_key(vk, up=False):
    if os.name != "nt":
        return False
    ki = _KEYBDINPUT(0, 0, KEYEVENTF_KEYUP if up else 0, 0, None)
    ki.wVk = int(vk)
    item = _INPUT()
    item.type = 1  # INPUT_KEYBOARD
    item.union.ki = ki
    return _send_input(item)


def _send_char(char):
    """Type one character with a matching key-up, so keys never stick."""
    if os.name != "nt":
        return False
    code = ord(char)
    down = _KEYBDINPUT(0, code, KEYEVENTF_UNICODE, 0, None)
    up = _KEYBDINPUT(0, code, KEYEVENTF_UNICODE | KEYEVENTF_KEYUP, 0, None)
    pressed = _INPUT()
    pressed.type = 1
    pressed.union.ki = down
    released = _INPUT()
    released.type = 1
    released.union.ki = up
    ok = _send_input(pressed)
    time.sleep(0.002)
    return _send_input(released) and ok


def _press_vk(vk):
    return _send_key(vk, up=False) and _send_key(vk, up=True)


def _key_to_vk(key):
    key = str(key).strip().lower()
    if not key:
        return 0
    if key in _VK:
        return _VK[key]
    if len(key) == 1 and key.isalnum():
        return ord(key.upper())
    return 0


def _hotkey(keys):
    if os.name != "nt":
        return False
    keys = [str(key).strip().lower() for key in keys if str(key).strip()]
    if not keys:
        return False
    modifiers = [key for key in keys if key in ("ctrl", "control", "alt", "shift", "win", "windows")]
    normal = [key for key in keys if key not in modifiers]
    if not normal:
        return False
    vk = _key_to_vk(normal[-1])
    if not vk:
        return False
    modifier_vks = []
    for modifier in modifiers:
        mod_vk = _key_to_vk(modifier)
        if mod_vk:
            modifier_vks.append(mod_vk)
    for mod_vk in modifier_vks:
        _send_key(mod_vk, up=False)
    _send_key(vk, up=False)
    _send_key(vk, up=True)
    for mod_vk in reversed(modifier_vks):
        _send_key(mod_vk, up=True)
    return True


def _parse_key_combo(text):
    raw = str(text).strip().lower()
    raw = raw.replace("+", " ")
    raw = re.sub(r"\b(?:the|key|button|bar)\b", " ", raw)
    words = [word for word in re.split(r"\s+", raw) if word]
    keys = []
    for word in words:
        word = {"control": "ctrl", "option": "alt", "return": "enter",
                "escape": "esc"}.get(word, word)
        if word in ("ctrl", "alt", "shift", "win", "windows") or _key_to_vk(word):
            keys.append("win" if word == "windows" else word)
        else:
            return []
    return keys


def _spoken_text(text):
    out = str(text)
    out = re.sub(r"\bnew paragraph\b", "\n\n", out, flags=re.IGNORECASE)
    out = re.sub(r"\b(?:new line|newline)\b", "\n", out, flags=re.IGNORECASE)
    return out


def _type_text_now(text):
    """Type text into whatever window currently has focus (stdlib only)."""
    if os.name != "nt":
        return False
    text = _spoken_text(text)
    if not text:
        return True
    if len(text) > 600 or any(ord(char) > 0xFFFF for char in text):
        ok, _msg = clipboard_copy(text)
        if not ok:
            return False
        time.sleep(0.15)
        _hotkey(["ctrl", "v"])
        return True
    for char in text:
        if char == "\n":
            ok = _press_vk(0x0D)
        elif char == "\t":
            ok = _press_vk(0x09)
        else:
            ok = _send_char(char)
        if not ok:
            # Windows blocked injected input partway through - say so
            # instead of pretending the whole line landed.
            return False
        time.sleep(0.003)
    return True


def _type_into(hwnd, text):
    if hwnd and not _window_in_foreground(hwnd):
        _activate_hwnd(hwnd)
    if hwnd and not _window_in_foreground(hwnd):
        return False
    return _type_text_now(text)


def _hotkey_into(hwnd, keys):
    if hwnd and not _window_in_foreground(hwnd):
        _activate_hwnd(hwnd)
    if hwnd and not _window_in_foreground(hwnd):
        return False
    return _hotkey(keys)


def _press_media(name):
    vk = _MEDIA_VK.get(str(name).lower())
    if not vk:
        return False
    return _press_vk(vk)


def _quick_file(name):
    """Fast, shallow search of the usual folders for a spoken filename."""
    needle = str(name).strip().strip('"').strip("'").lower()
    if not needle:
        return None
    deadline = time.time() + 1.8
    roots = [Path.home() / "Desktop", Path.home() / "Documents",
             Path.home() / "Downloads", Path.home() / "Pictures", Path.home()]
    skip = ("node_modules", "__pycache__", "AppData", "Windows", ".git", "venv")
    for root in roots:
        if not root.exists():
            continue
        for dirpath, dirnames, filenames in os.walk(str(root)):
            if time.time() > deadline:
                return None
            dirnames[:] = [d for d in dirnames if not d.startswith(".") and d not in skip]
            try:
                depth = len(Path(dirpath).relative_to(root).parts)
            except Exception:
                depth = 0
            if depth >= 3:
                dirnames[:] = []
            for dirname in list(dirnames):
                if needle in dirname.lower():
                    return Path(dirpath) / dirname
            for filename in filenames:
                if needle in filename.lower():
                    return Path(dirpath) / filename
    return None


def _resolve_path_arg(value):
    raw = str(value or "").strip().strip('"').strip("'")
    if not raw:
        return None
    if re.match(r"^https?://", raw, re.IGNORECASE):
        return None
    expanded = Path(os.path.expandvars(os.path.expanduser(raw)))
    if _looks_like_path(raw):
        try:
            if expanded.exists():
                return expanded
        except Exception:
            pass
    key = normalize_key(raw)
    if key in FOLDERS and FOLDERS[key].exists():
        return FOLDERS[key]
    folder_key = _fuzzy_key(key, FOLDERS)
    if folder_key and FOLDERS[folder_key].exists():
        return FOLDERS[folder_key]
    if re.search(r"\.[a-z0-9]{1,6}$", raw, re.IGNORECASE) or " " in raw:
        return _quick_file(raw)
    return None


def _resolve_url_arg(value):
    raw = str(value or "").strip().strip('"').strip("'")
    if not raw:
        return None
    if re.match(r"^https?://", raw, re.IGNORECASE):
        return raw
    key = normalize_key(raw)
    site_key = key if key in SITES else _fuzzy_key(key, SITES)
    if site_key:
        return SITES[site_key]
    if re.match(r"^www\.", raw, re.IGNORECASE):
        return "https://" + raw
    if re.fullmatch(r"[a-z0-9][a-z0-9\-]*(\.[a-z0-9\-]+)+", key) and \
            not key.endswith((".exe", ".lnk", ".py")):
        return "https://" + key
    path = _resolve_path_arg(raw)
    if path:
        try:
            return path.as_uri()
        except Exception:
            return None
    return None


def _browser_command(info):
    for process in info.get("processes") or []:
        name = process.lower()
        if name in BROWSER_PROCESSES:
            return BROWSER_PROCESSES[name]
    target = str(info.get("target") or "").lower()
    if target in BROWSER_PROCESSES.values():
        return target
    return ""


def _browser_open_url(info, url):
    command = _browser_command(info)
    if command:
        ok, err = _start_command([command, url])
        if ok:
            return True, err
    ok, message = open_url(url)
    return ok, message


def _resolve_app_target(value, info=None):
    """Resolve the target of 'open X in app': site, URL, file or folder."""
    raw = str(value or "").strip().strip('"').strip("'")
    if not raw:
        return None, None
    path = _resolve_path_arg(raw)
    if path:
        return ("folder" if path.is_dir() else "path"), path
    url = _resolve_url_arg(raw)
    if url:
        return "url", url
    return None, None


def _launch_app_with_path(info, path):
    if not info:
        return False, ""
    target = str(info.get("target") or "")
    key = normalize_key(info.get("key") or "")
    try:
        if key in ("explorer", "file explorer", "files"):
            os.startfile(str(path))  # type: ignore[attr-defined]
            return True, "Opened %s in File Explorer." % Path(path).name
        if target and ":" not in target and "\\" not in target and "/" not in target:
            ok, _err = _start_command([target, str(path)])
            if ok:
                return True, "Opened %s in %s." % (Path(path).name, info.get("label") or key)
    except Exception:
        pass
    return False, ""


def _app_task_data(info, tasks):
    return {
        "app": info.get("key") or info.get("label") or "",
        "tasks": tasks,
    }


def _task_allowed(info, tasks):
    for task in tasks:
        name = task.get("task")
        arg = str(task.get("arg") or "").strip()
        if name == "run" and not _is_terminal(info):
            return False
        if name == "play" and arg and not (_is_browser(info) or _is_media_app(info)
                                          or str(info.get("key")) == "youtube"):
            return False
    return True


def _task_open_sane(info, tasks):
    """'open chrome' after 'open notepad' means two apps, not a Notepad task."""
    if _is_browser(info):
        return True
    for task in tasks:
        if task.get("task") != "open":
            continue
        kind, _resolved = _fuzzy_open_target(task.get("arg") or "")
        if kind == "app":
            return False
    return True


def _parse_task_phrase(rest):
    """Turn one task phrase into a structured action, preserving typed text."""
    r = str(rest or "").strip().strip(" ,.;")
    if not r:
        return None
    r = re.sub(r"^(?:and|then|to|please)\s+", "", r, flags=re.IGNORECASE)
    r = re.sub(r"\s+please$", "", r, flags=re.IGNORECASE).strip()
    lower = r.lower()

    # Exact shortcut phrases first ("save as" is handled below).
    if lower in APP_TASK_SHORTCUTS and lower != "save":
        return {"task": "hotkey", "keys": list(APP_TASK_SHORTCUTS[lower]),
                "arg": lower}

    # Press / hit a key or combo.
    match = re.match(r"^(?:press|hit|tap)\s+(?:the\s+)?(.+?)(?:\s+key)?$", r, re.IGNORECASE)
    if match:
        keys = _parse_key_combo(match.group(1))
        if keys:
            return {"task": "press", "keys": keys, "arg": match.group(1)}

    # Media controls, before generic "play <thing>".
    if lower in ("pause", "pause music", "pause the music", "hold on", "resume",
                 "resume music", "unpause", "stop music", "stop the music"):
        action = "pause" if lower.startswith(("pause", "hold")) else \
            ("stop" if lower.startswith("stop") else "resume")
        return {"task": "media", "arg": action}
    if lower in ("next", "next track", "next song", "skip", "skip song", "skip track",
                 "previous", "previous track", "previous song", "last track"):
        action = "previous" if lower.startswith(("previous", "last")) else "next"
        return {"task": "media", "arg": action}
    if lower in ("mute", "mute it", "unmute", "unmute it"):
        return {"task": "media", "arg": "mute"}
    if lower in ("volume up", "turn it up", "louder"):
        return {"task": "media", "arg": "volumeup"}
    if lower in ("volume down", "turn it down", "quieter"):
        return {"task": "media", "arg": "volumedown"}
    if lower in ("play", "play music", "play some music", "play something",
                 "start playing", "start the music"):
        return {"task": "media", "arg": "play"}

    # Save As has to come before plain Save.
    match = re.match(r"^save\s+(?:it\s+|this\s+|that\s+)?(?:as|to)\s+(.+)$",
                     r, re.IGNORECASE)
    if match:
        return {"task": "save_as", "arg": match.group(1).strip()}

    # Scroll and zoom.
    match = re.match(r"^(?:scroll|page)\s+(up|down)(?:\s+(\d+))?$", r, re.IGNORECASE)
    if match:
        times = int(match.group(2) or 4)
        return {"task": "scroll", "arg": match.group(1).lower(), "times": min(30, max(1, times))}
    if lower in ("zoom in", "zoom out", "reset zoom"):
        return {"task": "hotkey", "keys": list(APP_TASK_SHORTCUTS[lower][:])}

    # Back / forward before "go to".
    if lower in ("go back", "back", "previous page"):
        return {"task": "hotkey", "keys": ["alt", "left"]}
    if lower in ("go forward", "forward", "next page"):
        return {"task": "hotkey", "keys": ["alt", "right"]}

    # Type / write text.
    match = re.match(r"^(?:type|write|enter|fill in|fill out|put in|put down|put)\s+(.+)$",
                     r, re.IGNORECASE)
    if match:
        text = match.group(1).strip().strip('"')
        if text:
            return {"task": "type", "arg": text}

    # Send / say - type it and press Enter.
    match = re.match(r"^(?:send|say|submit)\s+(.+)$", r, re.IGNORECASE)
    if match:
        text = match.group(1).strip().strip('"')
        if text:
            return {"task": "send", "arg": text}
    # Ask / prompt - same keystrokes, but a question, so sites can use a query URL.
    match = re.match(r"^(?:ask|prompt)\s+(.+)$", r, re.IGNORECASE)
    if match:
        text = match.group(1).strip().strip('"')
        if text:
            return {"task": "ask", "arg": text}

    # Search / lookup inside the app.
    match = re.match(r"^(?:search(?:\s+(?:the\s+web|youtube))?(?:\s+for)?|"
                     r"google|look up|look for|find|browse)\s+(.+)$", r, re.IGNORECASE)
    if match:
        text = match.group(1).strip().strip('"')
        if text:
            return {"task": "search", "arg": text}
    if lower == "search":
        return {"task": "hotkey", "keys": ["ctrl", "f"]}

    # Play / listen / watch.
    match = re.match(r"^(?:play|listen to|put on|watch|queue up|start playing|play some)\s+(.+)$",
                     r, re.IGNORECASE)
    if match:
        text = match.group(1).strip().strip('"')
        if text:
            return {"task": "play", "arg": text}

    # Run a command in a terminal.
    match = re.match(r"^(?:run|execute)\s+(.+)$", r, re.IGNORECASE)
    if match:
        command = match.group(1).strip().strip('"')
        if command:
            return {"task": "run", "arg": command}

    # Open / go to / visit something inside the app.
    match = re.match(r"^(?:open|go to|goto|visit|navigate to|load)\s+(.+)$",
                     r, re.IGNORECASE)
    if match:
        target = match.group(1).strip().strip('"')
        if target:
            return {"task": "open", "arg": target}

    # Plain save last.
    if lower in ("save", "save the file", "save file", "save it"):
        return {"task": "hotkey", "keys": ["ctrl", "s"], "arg": "save"}

    # Wait / pause - let an app (AI) respond before copying.
    match = re.match(r"^(?:wait|pause|hold|sleep)\s*(?:for)?\s*(\d+(?:\.\d+)?)\s*(?:seconds?|secs?|s)?$", r, re.IGNORECASE)
    if match:
        return {"task": "wait", "seconds": float(match.group(1)), "arg": match.group(1)}
    if lower in ("wait", "pause", "hold", "sleep"):
        return {"task": "wait", "seconds": 3.0, "arg": "3"}

    # Switch to another app mid-chain.
    match = re.match(r"^(?:switch|switch to|switch app|go to|change to|focus)\s+(.+)$", r, re.IGNORECASE)
    if match:
        return {"task": "switch_app", "arg": match.group(1).strip(), "app": match.group(1).strip()}

    # Explicit copy / paste / select all (also available as hotkeys above).
    if lower in ("copy", "copy that", "copy it", "copy all"):
        return {"task": "copy", "keys": ["ctrl", "c"], "arg": "copy"}
    if lower in ("paste", "paste that", "paste it", "paste all"):
        return {"task": "paste", "keys": ["ctrl", "v"], "arg": "paste"}
    if lower in ("select all", "select everything", "highlight all"):
        return {"task": "select_all", "keys": ["ctrl", "a"], "arg": "select all"}

    return None


def _parse_task_chain(rest):
    """Parse 'type hello and press enter' into a list of tasks."""
    r = str(rest or "").strip().strip(" ,.;")
    if not r:
        return None
    chunks = re.split(r"(?:\s*[,;]\s*|\s+)(?:and\s+then|then)\s+", r, flags=re.IGNORECASE)
    if len(chunks) > 1:
        parsed = [_parse_task_phrase(chunk) for chunk in chunks]
        if all(parsed):
            return parsed
    pieces = re.split(
        r"[\s,;]+and\s+(?=(?:save|press|hit|tap|search|play|open|run|refresh|reload|"
        r"copy|paste|select all|undo|redo|scroll|zoom|go back|go forward|"
        r"new tab|close tab|type|write|send|ask)\b)",
        r, flags=re.IGNORECASE,
    )
    if len(pieces) > 1:
        parsed = [_parse_task_phrase(piece) for piece in pieces]
        if all(parsed):
            return parsed
    single = _parse_task_phrase(r)
    return [single] if single else None


def _parse_task_in_app(text):
    """Parse 'search cats in chrome' / 'play jazz on spotify'."""
    match = re.match(r"^(.*)\s+(?:in|on|using|with)\s+(.+)$", str(text).strip(),
                     re.IGNORECASE)
    if not match:
        return None
    task_part, app_part = match.group(1).strip(), match.group(2).strip()
    info = resolve_task_app(app_part)
    if not info:
        return None
    tasks = _parse_task_chain(task_part)
    if not tasks or not _task_allowed(info, tasks) or not _task_open_sane(info, tasks):
        return None
    return _app_task_data(info, tasks)


def _parse_app_prefix(text):
    """Parse 'chrome search cats' / 'notepad type hello world'."""
    body = str(text or "").strip().strip(" ,.;")
    words = body.split()
    if len(words) < 2:
        return None
    # Shortest app name first: "notepad and type hello then save" must not
    # swallow "and type hello then" as part of the fuzzy app name.
    for count in range(1, min(6, len(words) - 1) + 1):
        app_text = " ".join(words[:count])
        info = resolve_task_app(app_text)
        if not info:
            continue
        rest = " ".join(words[count:]).strip(" ,.;")
        rest = re.sub(r"^(?:and|then)\s+", "", rest, flags=re.IGNORECASE)
        tasks = _parse_task_chain(rest)
        if tasks and _task_allowed(info, tasks) and _task_open_sane(info, tasks):
            return _app_task_data(info, tasks)
    return None


def parse_app_task(text):
    """Understand 'open <app> and <task>' style commands, with any app name."""
    raw = str(text or "").strip()
    if not raw or not APP_TASK_SIGNAL.search(raw):
        return None
    raw = strip_courtesy(re.sub(r"[.!?]+$", "", raw).strip())
    raw = re.sub(
        r"^(?:i\s+(?:want|would\s+like|'d\s+like|need)\s+to|"
        r"i'm\s+going\s+to|let\s+me)\s+", "", raw, flags=re.IGNORECASE,
    ).strip()
    if not raw:
        return None

    # "ask chatgpt how ...", "prompt claude to write a poem" - the app comes
    # right after the verb, and the rest is the question.
    leading_ask = re.match(r"^(?:ask|prompt)\s+(.+)$", raw, re.IGNORECASE)
    if leading_ask:
        words = leading_ask.group(1).split()
        stop = {"me", "us", "a", "an", "the", "it", "this", "that", "my", "your",
                "him", "her", "them", "you", "please"}
        for count in range(1, min(6, len(words)) + 1):
            app_text = " ".join(words[:count])
            if count == 1 and normalize_key(app_text) in stop:
                continue
            info = resolve_task_app(app_text)
            if not info:
                continue
            rest = " ".join(words[count:]).strip(" ,.;")
            if not rest:
                continue
            rest = re.sub(r"^(?:to|about)\s+", "", rest, flags=re.IGNORECASE)
            if not rest:
                continue
            task = {"task": "ask", "arg": rest}
            if _is_text_app(info):
                typed = re.match(r"^(?:type|enter|fill in|fill out)\s+(.+)$",
                                 rest, re.IGNORECASE)
                if typed:
                    task = {"task": "type", "arg": typed.group(1)}
            if _task_allowed(info, [task]):
                return _app_task_data(info, [task])

    # "open youtube in chrome" and "search cats in chrome" first.
    result = _parse_task_in_app(raw)
    if result:
        return result

    opened = re.match(
        r"^(?:open|launch|start|fire up|load up|bring up|pull up)\s+(.+)$",
        raw, re.IGNORECASE,
    )
    body = opened.group(1).strip() if opened else raw

    # "in chrome, search cats"
    match = re.match(r"^(?:in|on|using|with)\s+(.+)$", body, re.IGNORECASE)
    if match:
        result = _parse_app_prefix(match.group(1))
        if result:
            return result

    result = _parse_task_in_app(body)
    if result:
        return result
    return _parse_app_prefix(body)


def _app_task_classification(parsed):
    """Shared classify() result for a parsed app task."""
    tasks = parsed.get("tasks") or []
    if normalize_key(parsed.get("app")) in ("youtube", "yt") and tasks and \
            all(item.get("task") in ("search", "play") and item.get("arg")
                for item in tasks):
        return "youtube", _clean_target(tasks[0].get("arg"))
    return "app_task", json.dumps(parsed)


def parse_followup_task(text, ctx):
    """A short task aimed at the app that was just opened/used."""
    if not ctx:
        return None
    last_app = str(ctx.get("last_app") or "").strip()
    if not last_app:
        return None
    turn = int(ctx.get("turn", 0) or 0)
    last_turn = int(ctx.get("last_app_turn", turn) or 0)
    if turn - last_turn > 2:
        return None
    raw = str(text or "").strip()
    if not raw or not re.match(
            r"^(?:type|write|enter|send|say|ask|press|hit|tap|save|refresh|reload|"
            r"scroll|zoom|new tab|close tab|next tab|previous tab|go back|go forward|"
            r"select all|copy|paste|cut|undo|redo|pause|resume|"
            r"next|previous|skip|stop|mute)\b", raw, re.IGNORECASE):
        return None
    if re.search(r"\bclipboard\b", raw, re.IGNORECASE):
        return None
    if re.sub(r"[.!?]+$", "", raw.lower()).strip() in (
            "save this", "save that", "remember this", "remember that", "note this"):
        return None
    info = resolve_task_app(last_app)
    if not info:
        return None
    tasks = _parse_task_chain(raw)
    if not tasks or not _task_allowed(info, tasks):
        return None
    if not (_is_browser(info) or _is_media_app(info) or _is_text_app(info)):
        # For other apps only explicit typing/key tasks are safe follow-ups.
        if any(task.get("task") in ("play", "media") for task in tasks):
            return None
    return _app_task_data(info, tasks)


def _task_search_url(arg, force_youtube=False):
    query = str(arg or "").strip()
    if not query:
        return None
    if force_youtube or re.search(r"\bon youtube\b", query, re.IGNORECASE):
        query = re.sub(r"\s+on youtube$", "", query, flags=re.IGNORECASE)
        return "https://www.youtube.com/results?search_query=" + quote(query)
    return "https://www.google.com/search?q=" + quote(query)


def _site_task_url(info, task, arg):
    key = normalize_key(info.get("key") or "")
    template = SITE_SEARCH_URLS.get(key)
    name = task.get("task")
    if name in ("search", "play"):
        if key == "youtube":
            return "https://www.youtube.com/results?search_query=" + quote(arg)
        if template:
            return template % quote(arg)
        return _task_search_url(arg, force_youtube=(name == "play"))
    if name in ("ask", "type") and template:
        return template % quote(arg)
    if name in ("open", "goto"):
        return _resolve_url_arg(arg)
    return None


def _run_site_task(info, task, cfg, ctx, messages):
    name = task.get("task")
    arg = str(task.get("arg") or "").strip()
    key = normalize_key(info.get("key") or "")
    label = info.get("label") or key.title()
    url = _site_task_url(info, task, arg) if arg else None

    if name in ("search", "play") and arg:
        if key == "youtube":
            ok, msg = youtube_search(arg)
            messages.append("Pulled up '%s' on YouTube." % arg if ok else msg)
        elif url:
            ok, msg = open_url(url)
            messages.append(("Searched %s for '%s'." % (label, arg)) if ok else msg)
        else:
            messages.append("I couldn't search %s for that." % label)
        if ctx is not None:
            ctx["last_query"] = arg
        return
    if name in ("open", "goto") and arg:
        if url:
            ok, msg = open_url(url)
            messages.append(("Opened %s." % url) if ok else msg)
        else:
            messages.append("I couldn't find '%s'." % arg)
        return
    if name in ("ask", "type") and arg:
        if url:
            ok, msg = open_url(url)
            if ok:
                messages.append("Asked %s that." % label if name == "ask"
                                else "Put that in %s." % label)
            else:
                messages.append(msg)
        else:
            messages.append("I couldn't do that in %s." % label)
        return
    if name == "send":
        messages.append("I can't send messages in %s yet." % label)
        return
    if name == "media" and _press_media(arg):
        messages.append("Sent %s to %s." % (arg, label))
        return
    if name == "hotkey":
        ok, _msg = open_url(info.get("target") or info.get("url") or "")
        time.sleep(0.8)
        hwnd = _activate_app(info, timeout=5.0)
        if hwnd and _hotkey_into(hwnd, task.get("keys") or []):
            messages.append("Pressed %s in %s." % ("+".join(task.get("keys") or []), label))
        else:
            messages.append("Couldn't reach %s to press that." % label)
        return
    messages.append("I couldn't do that in %s." % label)


def _maybe_generate(text, cfg, ctx, info):
    """For 'write a poem/letter...' in an editor, actually compose it first."""
    if not _is_text_app(info):
        return text, ""
    match = re.match(
        r"^(?:a|an|the)?\s*(poem|story|letter|essay|email|message|paragraph|"
        r"song|rap|speech|summary|report)\b", str(text).strip(), re.IGNORECASE)
    if not match or len(str(text).split()) < 2:
        return text, ""
    prompt = (
        "Write the following for the user, ready to paste into a document. "
        "Return only the finished text, no commentary, no markdown: %s"
    ) % text
    print(dim("  ~ writing that for you..."))
    generated = free_brain(prompt, cfg, ctx)
    if not generated:
        return None, "I couldn't reach my writing brain just now - try again in a minute."
    return generated, ""


def _run_browser_focus_task(info, task, hwnd, cfg=None):
    name = task.get("task")
    arg = str(task.get("arg") or "").strip()
    label = info.get("label") or "the browser"
    if name in ("type", "send", "ask"):
        if not _hotkey_into(hwnd, ["ctrl", "l"]):
            return "I couldn't focus %s's address bar." % label
        time.sleep(0.15)
        if not _type_into(hwnd, arg):
            return "I couldn't type into %s." % label
        if name in ("send", "ask"):
            _press_vk(0x0D)
        return "Typed that into %s." % label
    if name == "run":
        _hotkey_into(hwnd, ["ctrl", "l"])
        time.sleep(0.15)
        _type_into(hwnd, arg)
        _press_vk(0x0D)
        return "Ran that in %s's address bar." % label
    if name in ("search", "find"):
        _hotkey_into(hwnd, ["ctrl", "f"])
        time.sleep(0.2)
        _type_into(hwnd, arg)
        _press_vk(0x0D)
        return "Found '%s' in %s." % (arg, label)
    if name == "media":
        if _press_media(arg):
            return "Sent %s to %s." % (arg, label)
        return "Couldn't send that media key."
    if name == "press":
        keys = task.get("keys") or []
        if len(keys) == 1:
            _press_vk(_key_to_vk(keys[0]))
        else:
            _hotkey_into(hwnd, keys)
        return "Pressed %s in %s." % ("+".join(keys), label)
    if name == "hotkey":
        keys = task.get("keys") or []
        _hotkey_into(hwnd, keys)
        return "Pressed %s in %s." % ("+".join(keys), label)
    if name == "scroll":
        vk = 0x22 if arg == "down" else 0x21
        for _ in range(int(task.get("times", 4) or 4)):
            _press_vk(vk)
        return "Scrolled %s in %s." % (arg, label)
    if name == "save_as":
        _hotkey_into(hwnd, ["ctrl", "shift", "s"])
        time.sleep(0.6)
        _type_into(hwnd, arg)
        _press_vk(0x0D)
        return "Opened Save As in %s." % label
    if name == "open":
        url = _resolve_url_arg(arg)
        if url:
            _browser_open_url(info, url)
            return "Opened %s in %s." % (arg, label)
        return "I couldn't find '%s'." % arg
    if name == "wait":
        seconds = float(task.get("seconds", 3.0) or 3.0)
        time.sleep(min(30.0, max(0.5, seconds)))
        return "Waited %s seconds." % seconds
    if name in ("copy", "paste", "select_all", "cut", "undo", "redo"):
        keys = task.get("keys") or []
        if not keys:
            keys = APP_TASK_SHORTCUTS.get(lower, [])
        if not keys:
            return "I don't know that keystroke."
        if not _hotkey_into(hwnd, keys):
            return "I couldn't press that in %s." % label
        return "Pressed %s in %s." % ("+".join(keys), label)
    if name in ("switch_app", "switch", "switch to"):
        target = str(task.get("arg") or "").strip()
        if not target:
            return "I need an app name to switch to."
        target_info = resolve_task_app(target)
        if not target_info:
            return "I couldn't find '%s' to switch to." % target
        ok, _msg, thwnd = _ensure_app_ready(target_info, cfg)
        if not ok or not thwnd:
            return "I couldn't bring %s to the front." % target_info.get("label") or target
        return "Switched to %s." % target_info.get("label") or target
    return "I couldn't do that in %s." % label


def _run_browser_tasks(info, tasks, cfg, ctx, messages):
    label = info.get("label") or "the browser"
    focus_tasks = []
    for task in tasks:
        name = task.get("task")
        arg = str(task.get("arg") or "").strip()
        if name == "search" and arg:
            url = _task_search_url(arg)
            ok, msg = _browser_open_url(info, url) if url else (False, "")
            messages.append("Searched %s for '%s'." % (label, arg) if ok else
                            (msg or "I couldn't search."))
            if ctx is not None:
                ctx["last_query"] = arg
        elif name == "play" and arg:
            url = _task_search_url(arg, force_youtube=True)
            ok, msg = _browser_open_url(info, url)
            messages.append("Pulled up '%s' on YouTube in %s." % (arg, label) if ok else msg)
            if ctx is not None:
                ctx["last_query"] = arg
        elif name in ("open", "goto") and arg:
            url = _resolve_url_arg(arg)
            if url:
                ok, msg = _browser_open_url(info, url)
                messages.append("Opened %s in %s." % (arg, label) if ok else msg)
            else:
                messages.append("I couldn't find '%s'." % arg)
        elif name == "ask" and arg:
            url = _task_search_url(arg)
            ok, msg = _browser_open_url(info, url)
            messages.append("Searched %s for '%s'." % (label, arg) if ok else msg)
        else:
            focus_tasks.append(task)

    if not focus_tasks:
        return
    hwnd = _activate_app(info, timeout=1.2)
    if not hwnd:
        ok, _msg, _hwnd = _ensure_app_ready(info, cfg)
        hwnd = _hwnd
        if not ok or not hwnd:
            messages.append("I couldn't get %s's window in front, so I didn't type anything." % label)
            return
    for task in focus_tasks:
        messages.append(_run_browser_focus_task(info, task, hwnd, cfg))


def _spotify_search(arg):
    uri = "spotify:search:" + quote(str(arg))
    try:
        os.startfile(uri)  # type: ignore[attr-defined]
        return True, ""
    except Exception:
        ok, msg = open_url("https://open.spotify.com/search/" + quote(str(arg)))
        return ok, msg


def _run_media_tasks(info, tasks, cfg, ctx, messages):
    label = info.get("label") or "the media app"
    key = normalize_key(info.get("key") or "")
    for task in tasks:
        name = task.get("task")
        arg = str(task.get("arg") or "").strip()
        if name in ("play", "search") and arg:
            if "spotify" in (key + " " + label).lower():
                ok, msg = _spotify_search(arg)
                messages.append("Spotify's searching for '%s'." % arg if ok else msg)
            elif _is_media_app(info):
                path = _resolve_path_arg(arg)
                if path:
                    ok, _err = _launch_app_with_path(info, path)
                    messages.append("Opened %s in %s." % (Path(path).name, label) if ok
                                    else "Opened %s." % arg)
                elif _press_media("play"):
                    messages.append("Sent play to %s." % label)
            else:
                messages.append("I couldn't play '%s' in %s." % (arg, label))
            if ctx is not None:
                ctx["last_query"] = arg
            continue
        if name == "media":
            action = arg or "play"
            if not _press_media(action):
                messages.append("Couldn't send that media key.")
                continue
            friendly = {
                "play": "Resumed", "pause": "Paused", "resume": "Resumed",
                "stop": "Stopped", "next": "Skipped", "previous": "Went back",
                "mute": "Toggled mute on", "volumeup": "Turned up",
                "volumedown": "Turned down",
            }.get(action, "Sent a key to")
            messages.append("%s %s." % (friendly, label))
            continue
        if name in ("hotkey", "press", "type", "send", "ask", "save_as", "scroll"):
            # These need the real window focused.
            hwnd = _activate_app(info, timeout=1.5)
            if not hwnd:
                ok, _msg, hwnd = _ensure_app_ready(info, cfg)
                if not ok or not hwnd:
                    messages.append("Couldn't get %s in front." % label)
                    continue
            messages.append(_run_browser_focus_task(info, task, hwnd))
            continue
        messages.append("I couldn't do that in %s." % label)


def _run_open_in_app(info, hwnd, arg):
    label = info.get("label") or info.get("key") or "the app"
    kind, target = _resolve_app_target(arg, info)
    explorer_app = normalize_key(info.get("key") or "") in (
        "explorer", "file explorer", "files")
    if kind in ("path", "folder"):
        path = Path(str(target))
        if kind == "folder" or path.is_dir() or explorer_app:
            os.startfile(str(path))  # type: ignore[attr-defined]
            return "Opened %s." % path.name
        ok, message = _launch_app_with_path(info, path)
        if ok:
            return message
        if _is_text_app(info) and hwnd:
            _hotkey_into(hwnd, ["ctrl", "o"])
            time.sleep(0.6)
            if _type_into(hwnd, str(path)):
                _press_vk(0x0D)
                return "Opened %s in %s." % (path.name, label)
        return "I couldn't open that in %s." % label
    if kind == "url":
        ok, message = open_url(str(target))
        return "Opened %s in your browser." % arg if ok else message
    return "I couldn't find '%s'." % arg


def _run_one_app_task(info, task, hwnd, cfg, ctx):
    name = task.get("task")
    arg = str(task.get("arg") or "").strip()
    label = info.get("label") or info.get("key") or "the app"

    if name == "type":
        text, note = _maybe_generate(arg, cfg, ctx, info)
        if text is None:
            return note
        if not _type_into(hwnd, text):
            return "I couldn't type into %s - the window may have lost focus." % label
        return "Wrote it in %s." % label if text != arg else "Typed that into %s." % label
    if name in ("send", "ask"):
        if not _type_into(hwnd, arg):
            return "I couldn't type into %s." % label
        _press_vk(0x0D)
        return "Sent that in %s." % label
    if name in ("search", "find"):
        if not _hotkey_into(hwnd, ["ctrl", "f"]):
            return "I couldn't open search in %s." % label
        time.sleep(0.25)
        if not _type_into(hwnd, arg):
            return "I couldn't type into %s." % label
        _press_vk(0x0D)
        return "Searched %s for '%s'." % (label, arg)
    if name == "open":
        return _run_open_in_app(info, hwnd, arg)
    if name == "run":
        if not _type_into(hwnd, arg):
            return "I couldn't type into %s." % label
        _press_vk(0x0D)
        return "Ran '%s' in %s." % (arg, label)
    if name == "save_as":
        _hotkey_into(hwnd, ["ctrl", "shift", "s"])
        time.sleep(0.6)
        _type_into(hwnd, arg)
        _press_vk(0x0D)
        return "Opened Save As in %s." % label
    if name == "press":
        keys = task.get("keys") or []
        if len(keys) == 1:
            _press_vk(_key_to_vk(keys[0]))
        else:
            _hotkey_into(hwnd, keys)
        return "Pressed %s in %s." % ("+".join(keys), label)
    if name == "hotkey":
        keys = task.get("keys") or []
        if not _hotkey_into(hwnd, keys):
            return "I couldn't press that in %s." % label
        return "Pressed %s in %s." % ("+".join(keys), label)
    if name == "scroll":
        vk = 0x22 if arg == "down" else 0x21
        for _ in range(int(task.get("times", 4) or 4)):
            _press_vk(vk)
        return "Scrolled %s in %s." % (arg, label)
    if name == "media":
        if _press_media(arg or "play"):
            return "Sent %s to %s." % (arg or "play", label)
        return "Couldn't send that media key."
    if name == "play":
        if _is_media_app(info):
            return "Use play with a song, or say pause/next."
        return "I couldn't play that inside %s." % label
    if name == "wait":
        seconds = float(task.get("seconds", 3.0) or 3.0)
        time.sleep(min(30.0, max(0.5, seconds)))
        return "Waited %s seconds." % seconds
    if name in ("switch_app", "switch", "switch to"):
        target = str(task.get("arg") or "").strip()
        if not target:
            return "I need an app name to switch to."
        target_info = resolve_task_app(target)
        if not target_info:
            return "I couldn't find '%s' to switch to." % target
        ok, _msg, thwnd = _ensure_app_ready(target_info, cfg)
        if not ok or not thwnd:
            return "I couldn't bring %s to the front." % target_info.get("label") or target
        return "Switched to %s." % target_info.get("label") or target
    if name in ("copy", "paste", "select_all", "cut", "undo", "redo"):
        keys = task.get("keys") or []
        if not keys:
            keys = APP_TASK_SHORTCUTS.get(lower, [])
        if not keys:
            return "I don't know that keystroke."
        if not _hotkey_into(hwnd, keys):
            return "I couldn't press that in %s." % label
        return "Pressed %s in %s." % ("+".join(keys), label)
    return "I couldn't do that in %s." % label


def _run_app_tasks(info, tasks, cfg, ctx):
    messages = []
    if _is_browser(info):
        _run_browser_tasks(info, tasks, cfg, ctx, messages)
        return messages
    if _is_media_app(info) and any(task.get("task") == "media" or
                                   (task.get("task") in ("play", "search") and
                                    task.get("arg")) for task in tasks):
        _run_media_tasks(info, tasks, cfg, ctx, messages)
        return messages
    if _is_media_app(info) and all(task.get("task") == "media" for task in tasks):
        _run_media_tasks(info, tasks, cfg, ctx, messages)
        return messages

    ok, hwnd, message = _ensure_app_ready(info, cfg)
    if not ok:
        return [message]
    if message:
        messages.append(message)
    for task in tasks:
        messages.append(_run_one_app_task(info, task, hwnd, cfg, ctx))
        # If we switched apps, update hwnd so subsequent tasks go to the new window.
        if task.get("task") in ("switch_app", "switch", "switch to"):
            target = str(task.get("arg") or "").strip()
            if target:
                target_info = resolve_task_app(target)
                if target_info:
                    ok2, _msg2, new_hwnd = _ensure_app_ready(target_info, cfg)
                    if ok2 and new_hwnd:
                        hwnd = new_hwnd
    return messages


def run_app_task(data, cfg, ctx=None):
    """Open (or focus) an app and carry out the requested tasks inside it."""
    if ctx is None:
        ctx = new_context()
    if not cfg.get("app_tasks", True):
        return ("App tasks are turned off. Say 'turn app tasks on' or set "
                "app_tasks to true in apex_config.json.")
    tasks = data.get("tasks")
    if not tasks and data.get("task"):
        tasks = [{"task": data.get("task"), "arg": data.get("arg", "")}]
    tasks = [task for task in (tasks or []) if isinstance(task, dict) and task.get("task")]
    if not tasks:
        return "I need to know what to do in that app."
    info = resolve_task_app(data.get("app"))
    if not info:
        return "I couldn't find '%s' on this PC." % data.get("app")
    label = info.get("label") or info.get("key") or "that app"

    commands = [task.get("arg") for task in tasks if task.get("task") == "run"]
    if commands and cfg.get("confirm_dangerous", True) and not data.get("confirmed"):
        ctx["pending"] = {"intent": "app_task_confirmed", "arg": json.dumps(data)}
        return "Run '%s' in %s? Say yes or no." % (commands[0], label)

    messages = []
    if info.get("kind") == "site":
        for task in tasks:
            _run_site_task(info, task, cfg, ctx, messages)
    else:
        messages.extend(_run_app_tasks(info, tasks, cfg, ctx))

    ctx["last_app"] = info.get("key") or data.get("app")
    ctx["last_app_turn"] = int(ctx.get("turn", 0) or 0)
    safe_tasks = {"search", "play", "open", "goto", "media", "hotkey", "press"}
    if all(task.get("task") in safe_tasks for task in tasks):
        ctx["last_action"] = ("app_task", json.dumps(data))
    return " ".join(message for message in messages if message).strip() or \
        "Done in %s." % label


def _closeable(name):
    """Return the friendly process key for a spoken app name, or None."""
    key = normalize_key(name)
    if not key:
        return None
    return key if key in PROCESS_NAMES else _fuzzy_key(key, PROCESS_NAMES)


def _app_label(name):
    key = _closeable(name)
    if not key:
        return str(name).strip().title()
    app_key = key if key in APPS else _fuzzy_key(key, APPS)
    if app_key:
        return APPS[app_key][1]
    return key.replace("vs code", "VS Code").title()


def _tasklist_has(image):
    try:
        result = subprocess.run(
            ["tasklist", "/FI", "IMAGENAME eq %s" % image, "/NH"],
            capture_output=True, text=True, timeout=15, **_no_window_kwargs()
        )
        return image.lower() in (result.stdout or "").lower()
    except Exception:
        return False


def close_app(name):
    """Close a running app by friendly name. Returns (ok, message)."""
    raw = str(name).strip()
    if not raw:
        return False, "What should I close?"
    key = _closeable(raw)
    if key:
        images = PROCESS_NAMES[key]
    else:
        candidate = normalize_key(raw)
        if not candidate:
            return False, "What should I close?"
        images = [candidate if candidate.endswith(".exe") else candidate + ".exe"]
        key = candidate

    label = _app_label(key)
    running = [image for image in images if _tasklist_has(image)]
    if not running:
        return False, "%s isn't running right now." % label

    closed = []
    for image in running:
        try:
            result = subprocess.run(
                ["taskkill", "/F", "/IM", image],
                capture_output=True, text=True, timeout=25, **_no_window_kwargs()
            )
            if result.returncode == 0:
                closed.append(image)
        except Exception:
            continue
    if closed:
        return True, "Closed %s." % label
    return False, "Couldn't close %s - Windows blocked it." % label


def read_file(path):
    target = Path(os.path.expandvars(os.path.expanduser(str(path).strip().strip('"').strip("'"))))
    if not target.exists():
        return False, "No file at %s." % target
    if target.is_dir():
        return False, "%s is a folder - use list_folder." % target.name
    try:
        text = target.read_text(encoding="utf-8", errors="replace")
        more = "" if len(text) <= 4000 else "\n... (%d more characters)" % (len(text) - 4000)
        return True, text[:4000] + more
    except Exception as exc:
        return False, "Couldn't read that file (%s)." % exc


def write_file(path, content):
    target = Path(os.path.expandvars(os.path.expanduser(str(path).strip().strip('"').strip("'"))))
    if target.exists() and target.is_dir():
        return False, "%s is a folder." % target.name
    backup_note = ""
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            backup = target.with_suffix(target.suffix + ".bak")
            shutil.copy2(str(target), str(backup))
            backup_note = " (backup saved as %s)" % backup.name
        target.write_text(str(content), encoding="utf-8")
        return True, "Wrote %s%s." % (target.name, backup_note)
    except Exception as exc:
        return False, "Couldn't write that file (%s)." % exc


# --------------------------------------------------------------------------
# Offline creativity (templates when there is no API key)
# --------------------------------------------------------------------------


def offline_create(brief):
    brief = str(brief).strip() or "something new"

    if "name" in brief.lower():
        firsts = ["Ember", "North", "Static", "Velvet", "Iron", "Echo", "Cinder", "Drift", "Vanta", "Lumen"]
        seconds = ["& Oak", "Supply", "House", "Collective", "Works", "Lab", "Co.", "Union", "Studio", "Club"]
        combos = ["%s %s" % (first, second) for first in firsts for second in seconds]
        names = random.sample(combos, 6)
        return (
            "Offline I'm running names through templates, so treat these as sparks for '%s':\n%s\n"
            "My pick: %s - short, easy to say, fits on a sign."
            % (brief, "\n".join("  - " + n for n in names), names[0])
        )

    settings = [
        "a rain-soaked harbor town where the tide brings things back",
        "a floating market stitched between airships",
        "a city that rearranges itself every midnight",
        "an abandoned space station still running its old routines",
        "a forest where every tree remembers a different version of you",
        "a desert casino built on top of something sleeping",
    ]
    hooks = [
        "the hero trades memories instead of money",
        "every promise made there becomes physically real",
        "the rules change when the lights go out",
        "someone is quietly deleting people from history",
        "power is shared out by a machine nobody understands",
        "the only way out is to be forgotten",
    ]
    twists = [
        "the mentor was the client all along",
        "the prize is a warning, not a reward",
        "the villain is trying to stop something worse",
        "the map is the trap",
        "the hero has already done this and failed",
        "the thing everyone is hunting is the one asking for help",
    ]
    sparks = [
        "%s, where %s - and %s." % (random.choice(settings), random.choice(hooks), random.choice(twists))
        for _ in range(4)
    ]
    return (
        "Offline I only have templates, so these are sparks, not finished gold. For '%s':\n%s\n"
        "Best starting point: lean into the first one and build the ending from the twist. "
        "Add an API key and I can do a real diverge-and-refine pass."
        % (brief, "\n".join("  - " + s for s in sparks))
    )


# --------------------------------------------------------------------------
# Tool registry (shared by the online brain and the offline handler)
# --------------------------------------------------------------------------

TOOLS = {}


def register(name, description, params, fn, dangerous=False, hidden=False):
    TOOLS[name] = {
        "description": description,
        "params": params,
        "fn": fn,
        "dangerous": dangerous,
        "hidden": hidden,
    }


register(
    "open_app",
    "Open an app, folder, file, website or URL on the user's Windows PC. "
    "Handles names like chrome, spotify, notepad, roblox studio, downloads, youtube.",
    {"type": "object", "properties": {"name": {"type": "string", "description": "App, folder, site or path to open"}},
     "required": ["name"]},
    lambda a: open_app(a.get("name", "")),
)

register(
    "open_folder",
    "Open a folder in File Explorer. Accepts a known folder name (downloads, desktop, documents) or a full path.",
    {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]},
    lambda a: open_folder(a.get("path", "")),
    hidden=True,
)

register(
    "list_folder",
    "List the files and folders inside a directory.",
    {"type": "object", "properties": {"path": {"type": "string", "description": "Folder name or path; empty means home"}},
     "required": []},
    lambda a: list_folder(a.get("path", "")),
)

register(
    "open_url",
    "Open a specific URL in the default browser.",
    {"type": "object", "properties": {"url": {"type": "string"}}, "required": ["url"]},
    lambda a: open_url(a.get("url", "")),
    hidden=True,
)

register(
    "web_search",
    "Search the web with Google and show the results in the browser.",
    {"type": "object", "properties": {"query": {"type": "string"}}, "required": ["query"]},
    lambda a: web_search(a.get("query", "")),
)

register(
    "youtube_search",
    "Open YouTube search results - use for 'play X' or 'find this video' requests.",
    {"type": "object", "properties": {"query": {"type": "string"}}, "required": ["query"]},
    lambda a: youtube_search(a.get("query", "")),
)

register(
    "take_screenshot",
    "Capture the whole screen and save it as a PNG in Pictures/Apex Screenshots.",
    {"type": "object", "properties": {}},
    lambda a: take_screenshot(),
)

register(
    "write_note",
    "Save a note or fact to the user's persistent notes file.",
    {"type": "object", "properties": {"text": {"type": "string"}}, "required": ["text"]},
    lambda a: write_note(a.get("text", "")),
)

register(
    "read_notes",
    "Read back recent notes the user asked you to remember.",
    {"type": "object", "properties": {}},
    lambda a: (True, read_notes()) if read_notes() else (True, "No notes saved yet."),
)

register(
    "clipboard_copy",
    "Copy text to the Windows clipboard.",
    {"type": "object", "properties": {"text": {"type": "string"}}, "required": ["text"]},
    lambda a: clipboard_copy(a.get("text", "")),
)

register(
    "clipboard_paste",
    "Paste text from the Windows clipboard.",
    {"type": "object", "properties": {}},
    lambda a: clipboard_paste(),
)

register(
    "lock_pc",
    "Lock the Windows session immediately.",
    {"type": "object", "properties": {}},
    lambda a: lock_pc(),
)

register(
    "system_info",
    "Report OS, CPU, RAM and disk stats for the user's machine.",
    {"type": "object", "properties": {}},
    lambda a: system_info(),
)

register(
    "run_command",
    "Run a shell command in cmd.exe on the user's PC. The user gets a confirmation prompt.",
    {"type": "object", "properties": {"command": {"type": "string"}}, "required": ["command"]},
    lambda a: run_command(a.get("command", "")),
    dangerous=True,
)

register(
    "type_text",
    "Type text into the currently focused window using the keyboard.",
    {"type": "object", "properties": {"text": {"type": "string"}}, "required": ["text"]},
    lambda a: type_text(a.get("text", "")),
)

register(
    "find_file",
    "Search the user's Desktop, Documents, Downloads and home folders for a file by name fragment.",
    {"type": "object", "properties": {"name": {"type": "string", "description": "File name or part of it"}},
     "required": ["name"]},
    lambda a: find_file(a.get("name", "")),
)

register(
    "running_processes",
    "List the processes using the most memory right now - useful when the PC feels slow.",
    {"type": "object", "properties": {}},
    lambda a: running_processes(),
)

register(
    "diagnose_app",
    "Check whether an app is actually installed: looks in the app list, PATH, the Windows "
    "App Paths registry and Start Menu shortcuts. Use this when opening an app failed.",
    {"type": "object", "properties": {"name": {"type": "string"}}, "required": ["name"]},
    lambda a: diagnose_app(a.get("name", "")),
)

register(
    "read_file",
    "Read the text of a file on disk (first 4000 characters).",
    {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]},
    lambda a: read_file(a.get("path", "")),
)

register(
    "write_file",
    "Write text to a file on disk. Overwrites are backed up as .bak first. The user confirms.",
    {"type": "object", "properties": {"path": {"type": "string"}, "content": {"type": "string"}},
     "required": ["path", "content"]},
    lambda a: write_file(a.get("path", ""), a.get("content", "")),
    dangerous=True,
)

register(
    "close_app",
    "Close a running Windows application by name (chrome, spotify, notepad...). "
    "The user confirms before anything closes.",
    {"type": "object", "properties": {"name": {"type": "string"}}, "required": ["name"]},
    lambda a: close_app(a.get("name", "")),
    dangerous=True,
)


def tool_schemas():
    schemas = []
    for name, meta in TOOLS.items():
        schemas.append({
            "type": "function",
            "function": {
                "name": name,
                "description": meta["description"],
                "parameters": meta["params"],
            },
        })
    return schemas


def _confirm(prompt_text):
    if not _USE_COLOR:
        pass
    print(yellow("  ! " + prompt_text))
    try:
        answer = input(yellow("  Go ahead? (y/n) ")).strip().lower()
    except EOFError:
        return False
    return answer in ("y", "yes", "yeah", "yep", "do it", "sure")


def run_tool(name, args, cfg):
    """Execute a registered tool safely. Always returns a JSON-able dict."""
    meta = TOOLS.get(name)
    if not meta:
        return {"ok": False, "detail": "unknown tool: %s" % name}
    try:
        if meta["dangerous"] and cfg.get("confirm_dangerous", True):
            if name == "run_command":
                print(dim("  Apex wants to run: %s" % args.get("command", "")))
            if name == "write_file":
                print(dim("  Apex wants to write: %s" % args.get("path", "")))
            if name == "close_app":
                print(dim("  Apex wants to close: %s" % args.get("name", "")))
            if not _confirm("This one can change things on your PC."):
                return {"ok": False, "detail": "the user declined - do not retry, acknowledge briefly"}
        result = meta["fn"](args or {})
        if isinstance(result, tuple) and len(result) == 2:
            ok, msg = result
        else:
            ok, msg = True, str(result)
        # Special-case shell execution: run_command() just validates and returns the command.
        if name == "run_command" and ok:
            cmd = str(msg)
            proc = subprocess.run(
                cmd, shell=True, capture_output=True, text=True, timeout=180,
                cwd=str(Path.home())
            )
            out = (proc.stdout or "").strip()
            err = (proc.stderr or "").strip()
            detail = out if out else (err if err else "(no output, exit code %d)" % proc.returncode)
            return {"ok": proc.returncode == 0, "detail": detail[:1800], "exit_code": proc.returncode}
        print(dim("  > %s" % str(msg)[:160]))
        return {"ok": bool(ok), "detail": str(msg)}
    except Exception as exc:
        print(dim("  ! %s failed: %s" % (name, exc)))
        return {"ok": False, "detail": "%s failed: %s" % (name, exc)}


# --------------------------------------------------------------------------
# Offline intent classifier (works with no API key)
# --------------------------------------------------------------------------

GREETINGS = {
    "hi", "hello", "hey", "yo", "sup", "heya", "hiya", "howdy",
    "hey there", "hi there", "hello there", "good morning",
    "good afternoon", "good evening", "whats up", "what's up", "wassup",
}

COURTESY_PREFIXES = [
    "would you please", "can you please", "could you please",
    "would you", "can you", "could you", "will you",
    "hey apex", "hi apex", "ok apex", "okay apex", "apex", "please",
    "pls", "plz", "kindly",
]


def strip_courtesy(text):
    out = text
    changed = True
    while changed:
        changed = False
        lowered = out.lower()
        for prefix in COURTESY_PREFIXES:
            if lowered.startswith(prefix + " "):
                out = out[len(prefix) + 1:].strip()
                changed = True
                break
    return re.sub(r"[.!?]+$", "", out).strip()


# Common speech-to-text wording. Contractions are fixed before typo repair so
# "whats" becomes "what's" rather than being mangled into something else.
CONTRACTIONS = {
    "whats": "what's", "whatre": "what're", "whos": "who's", "wheres": "where's",
    "whens": "when's", "whys": "why's", "hows": "how's", "thats": "that's",
    "theres": "there's", "heres": "here's", "hes": "he's", "shes": "she's",
    "youre": "you're", "youve": "you've", "youll": "you'll", "youd": "you'd",
    "im": "i'm", "ive": "i've", "dont": "don't", "doesnt": "doesn't",
    "didnt": "didn't", "isnt": "isn't", "arent": "aren't", "wasnt": "wasn't",
    "werent": "weren't", "cant": "can't", "couldnt": "couldn't",
    "wouldnt": "wouldn't", "shouldnt": "shouldn't", "wont": "won't",
    "havent": "haven't", "hasnt": "hasn't", "hadnt": "hadn't", "aint": "ain't",
    "lets": "let's", "whts": "what's", "whtas": "what's", "wahts": "what's",
}

COMMON_TYPOS = {
    "teh": "the", "adn": "and", "waht": "what", "whta": "what",
    "wat": "what", "wats": "what's", "hwo": "how", "hwta": "what",
    "recieve": "receive",
    "seperate": "separate", "definately": "definitely", "alot": "a lot",
}

COMMAND_TYPOS = {
    "opne": "open", "oen": "open", "pen": "open", "opn": "open", "oepn": "open",
    "ope": "open", "openn": "open",
    "cloes": "close", "clsoe": "close", "clse": "close", "colse": "close",
    "serach": "search", "serch": "search", "sreach": "search", "serchh": "search",
    "seach": "search", "serachh": "search", "sarch": "search",
    "lauch": "launch", "strat": "start", "stratup": "start up",
    "paly": "play", "plsy": "play", "wathc": "watch", "quti": "quit",
    "calcuate": "calculate", "calc": "calculate", "conver": "convert",
    "deifne": "define", "defne": "define", "remmeber": "remember",
    "screnshot": "screenshot", "screenshot": "screenshot",
    "diagose": "diagnose", "troubleshoot": "troubleshoot",
}


COMMAND_VERBS = (
    "open", "launch", "start", "close", "quit", "play", "watch", "search",
    "google", "youtube", "define", "explain", "calculate", "convert", "remember",
    "note", "read", "find", "diagnose", "troubleshoot", "take", "screenshot",
    "lock", "copy", "run", "execute", "brainstorm", "create", "write", "tell",
    "show", "weather", "remind", "fix", "repair", "mute", "unmute",
)

POLITE_STARTERS = {
    "can", "could", "would", "will", "please", "pls", "plz", "kindly",
    "hey", "hi", "ok", "okay", "apex", "you", "me", "i", "a", "an", "the",
    "is", "are", "for", "about", "then", "and",
}


def normalize_contractions(text):
    """Repair the missing apostrophes speech recognition loves to drop."""
    def replace(match):
        word = match.group(0)
        return CONTRACTIONS.get(word, word)

    return re.sub(r"\b[a-z]+(?:'[a-z]+)?\b", replace, str(text))


def repair_command_typos(text):
    """Fix a misspelled command verb near the start, leaving targets alone."""
    words = str(text).split()
    if not words:
        return text
    for index in range(min(4, len(words))):
        word = words[index].lower().strip(",;:!?")
        if not word or "'" in word or word in POLITE_STARTERS:
            continue
        if word in COMMAND_TYPOS:
            words[index] = COMMAND_TYPOS[word]
            break
        if word in COMMON_TYPOS:
            words[index] = COMMON_TYPOS[word]
            continue
        if word in COMMAND_VERBS:
            break
        match = difflib.get_close_matches(word, COMMAND_VERBS, n=1, cutoff=0.86)
        if match:
            words[index] = match[0]
            break
    return " ".join(words)


NON_NAMES = {
    "later", "now", "back", "tomorrow", "today", "maybe", "please", "nothing",
    "everyone", "everybody", "crazy", "stupid", "dude", "bro", "man", "sir",
    "ma'am", "a lot", "the boss", "what", "who", "why", "how",
}


def _clean_name(value):
    name = re.sub(r"\s+(?:please|thanks|okay|ok|from now on)$", "",
                  str(value).strip(" .,!?"), flags=re.IGNORECASE)
    name = re.sub(r"^[^a-zA-Z]+", "", name).strip()
    if not name or len(name) > 40 or len(name.split()) > 3:
        return ""
    if name.lower() in NON_NAMES:
        return ""
    return " ".join(part[:1].upper() + part[1:] for part in name.split())


def _clean_city(value):
    city = re.sub(r"\s+(?:please|thanks|now|right now|these days)$", "",
                  str(value).strip(" .,!?"), flags=re.IGNORECASE)
    city = re.sub(r"^(?:the\s+)?city of\s+", "", city, flags=re.IGNORECASE)
    if not city or len(city) > 60 or not re.fullmatch(r"[a-zA-Z][a-zA-Z .'\-]*", city):
        return ""
    return city.title()


# --------------------------------------------------------------------------
# Natural language without command words
# --------------------------------------------------------------------------

MEDIA_WORDS = re.compile(
    r"\b(?:music|songs?|lo-?fi|jazz|hip ?hop|rock|classical|metal|pop|beats?|"
    r"playlist|podcast|audio|videos?)\b", re.IGNORECASE
)

NON_OPENABLE = {
    "help", "you", "that", "this", "it", "a break", "break", "time", "sleep",
    "some sleep", "to think", "space", "answers", "a minute", "a second",
    "the answer", "advice", "something else", "anything else",
}


def _natural_open_target(value):
    """Resolve a target when the user never said 'open'."""
    target = _clean_target(value)
    if not target:
        return None
    key = normalize_key(target)
    if key in NON_OPENABLE:
        return None
    if _fuzzy_open_target(key)[1]:
        return target
    stripped = re.sub(
        r"\b(?:the\s+)?(?:app|application|site|website|program|folder|page)\b",
        "", target, flags=re.IGNORECASE,
    ).strip()
    if stripped and len(stripped.split()) <= 5 and _is_openable(stripped):
        return stripped
    return None


def _open_best_match(name):
    """Return (score, target) for the most likely app/site/folder, or (0, '')."""
    key = normalize_key(name)
    if not key:
        return 0.0, ""
    best = (0.0, "")
    for kind in ("app", "site", "folder"):
        table = {"app": APPS, "site": SITES, "folder": FOLDERS}[kind]
        if key in table:
            return 1.0, key
        match = _fuzzy_match(key, table)
        if match and match[1] > best[0]:
            best = (float(match[1]), match[0])
    return best


def infer_natural_intent(text, body=""):
    """Infer an intent from plain speech with no command keyword at all."""
    t = (body or text or "").strip()
    if not t:
        return None, None

    # "get rid of chrome", "turn off spotify", "I'm done with discord"
    m = re.match(
        r"^(?:get rid of|stop|turn off|shut off|shut down|disable|kill off|"
        r"i don't need|i'm done with|im done with|done with)\s+(?:the\s+)?(.+)$", t)
    if m:
        target = _clean_target(m.group(1))
        if normalize_key(target) in PRONOUNS or _closeable(target):
            return "close", target

    # "I need chrome", "let's use spotify", "get me to github", "some paper please"
    m = re.match(
        r"^(?:i (?:need|want|wanna|would like|could use|could go for|'d like)|"
        r"let(?:'s| us) (?:use|get|go to|head to|check out)|"
        r"get|give me|bring|have)\s+(?:me\s+|us\s+)?(.+)$", t)
    if m:
        target = _natural_open_target(m.group(1))
        if target:
            return "open", target

    # "I want to hear some jazz", "lofi beats", "a little music"
    m = re.match(
        r"^(?:i (?:want|wanna|feel like|would like|need) (?:to )?(?:hear|listen to|listening to)|"
        r"let(?:'s| us) (?:hear|listen to)|hear some|listen to some|"
        r"i'm in the mood for|im in the mood for)\s+(.+)$", t)
    if m:
        return "youtube", _clean_target(m.group(1))
    if MEDIA_WORDS.search(t) and len(t.split()) <= 6 \
            and not re.match(
                r"^(?:what|who|why|how|when|where|which|do you|are you|would you|did you|"
                r"stop|pause|turn off|kill)\b", t):
        return "youtube", _clean_target(t)

    # "find me info on X", "dig up X", "look into X", "details about X"
    m = re.match(r"^(?:find|dig up|look into|research|look for|look up)\s+"
                 r"(?:me\s+|some\s+|out\s+)?(.+)$", t)
    if m and not re.search(r"\bfile\b", t):
        query = re.sub(r"^(?:info|information|details|stuff)\s+(?:on|about|for)\s+",
                       "", m.group(1), flags=re.IGNORECASE)
        return "search", _clean_target(query)
    m = re.match(r"^(?:info|information|details|stuff)\s+(?:on|about|for)\s+(.+)$", t)
    if m:
        return "search", _clean_target(m.group(1))

    # "grab a pic of the screen", "snap the display", "screen grab"
    if (re.search(r"\b(?:pic|pics|picture|photo|snap)\b", t)
            and re.search(r"\b(?:screen|display|monitor)\b", t)) or \
            re.fullmatch(r"(?:grab|capture|snap|save) (?:the )?(?:screen|display)|"
                         r"screen grab|screen cap", t):
        return "screenshot", ""

    # "keep that in mind", "hold onto this", "I need to remember ..."
    m = re.match(r"^(?:i need to remember|keep that in mind|hold (?:on to|onto)|"
                 r"save (?:that|this) for later|make a mental note of)\s+(.+)$", t)
    if m:
        return "note", _clean_target(m.group(1))
    if re.fullmatch(r"(?:what did i ask you to remember|what was i supposed to remember|"
                    r"remind me what i said)", t):
        return "read_notes", ""

    # "how much memory do I have", "what PC do I have", "tell me about my laptop"
    if re.search(r"\b(?:what pc do (?:i|you) have|what are my specs|what are the specs|"
                 r"how much (?:memory|ram|disk space) do i have|"
                 r"tell me about my (?:pc|computer|laptop))\b", t):
        return "sysinfo", ""

    if re.fullmatch(r"(?:lock (?:the )?(?:screen|workstation|desktop)|"
                    r"secure (?:my |the )?(?:pc|computer))", t):
        return "lock", ""

    m = re.match(r"^put (?:that|this|it) on (?:the |my )?clipboard$", t)
    if m:
        return "clipboard_last", ""

    m = re.match(r"^(?:(?:my|the)\s+)?(.+?)\s+"
                 r"(?:keeps crashing|stopped working|is acting up|is glitchy|froze up)\s*$", t)
    if m:
        target = _clean_target(m.group(1))
        if target and len(target.split()) <= 4:
            return "diagnose", target

    m = re.match(r"^where (?:did i put|is|are) (?:the |my )?(.+?)(?:\s+file)?$", t)
    if m:
        target = m.group(1).strip()
        if re.search(r"\.[a-z0-9]{1,5}$", target) or \
                re.search(r"\b(file|document|doc|report|photo)\b", t):
            return "find_file", _clean_target(target)

    # Deeper question forms that don't start with a question word Apex knows.
    m = re.match(r"^(?:what(?:'s| is) the difference between|compare|"
                 r"pros and cons of|advantages and disadvantages of)\s+(.+)$", t)
    if m:
        return "explain", _clean_target(m.group(1))
    m = re.match(r"^what do you know about\s+(.+)$", t)
    if m:
        return "answer", _clean_target(m.group(1))
    m = re.match(r"^where can i find\s+(.+)$", t)
    if m:
        target = _clean_target(m.group(1))
        if re.search(r"\.[a-z0-9]{1,5}$", target) or \
                re.search(r"\b(file|document|doc|report|photo)\b", t):
            return "find_file", target
        return "search", target

    # "do an ipconfig" without the word "run".
    m = re.match(r"^(?:do|perform)\s+(?:an?\s+|the\s+)?"
                 r"(ipconfig|whoami|systeminfo|tasklist|netstat|dir|ping)\b(.*)$", t)
    if m:
        return "command", (m.group(1) + m.group(2)).strip()

    return None, None


def _clean_target(value):
    """Trim the polite padding people add around names and commands."""
    out = str(value).strip()
    out = re.sub(r"^(?:the|my|our)\s+", "", out, flags=re.IGNORECASE)
    out = re.sub(
        r"\s+(?:for me|for us|please|now|right now|real quick|asap|will you|would you)$",
        "", out, flags=re.IGNORECASE,
    )
    return out.strip(" .,!?")


YES_WORDS = {
    "yes", "yeah", "yep", "yup", "sure", "ok", "okay", "do it", "go ahead",
    "affirmative", "please do", "yes please", "y", "send it", "confirm",
}
NO_WORDS = {
    "no", "nope", "nah", "don't", "dont", "no thanks", "no thank you",
    "negative", "n", "cancel that", "not now",
}


def classify(raw):
    """Turn a user line into (intent, argument). Pure function - no side effects."""
    original = re.sub(r"\s+", " ", str(raw).strip())
    text = original.lower()
    if not text:
        return "empty", ""
    learned = learned_aliases().get(normalize_key(text))
    if learned:
        text = re.sub(r"\s+", " ", str(learned).lower().strip())
    text = normalize_contractions(text)
    text = repair_command_typos(text)

    # Drop a leading wake word ("hey apex", "okay apex, ...") before parsing.
    wake = re.match(r"^(?:(?:hey|hi|yo|ok|okay)\s+)?apex\b[\s,!.?]*", text)
    if wake:
        text = text[wake.end():].strip()
        if not text:
            return "greeting", ""

    bare = re.sub(r"[.!?,]+$", "", text).strip()

    # Confirmations and cancellations (used when Apex has asked a yes/no question).
    if bare in YES_WORDS:
        return "confirm", ""
    if bare in NO_WORDS or bare in ("never mind", "nevermind", "forget it", "forget that",
                                    "drop it", "stop it", "cancel"):
        return "deny", ""

    if bare in GREETINGS:
        return "greeting", ""

    if bare.startswith(("how are you", "how r u", "how's it going", "how is it going",
                        "you good", "how have you been", "how you doing")):
        return "howareyou", ""

    if re.search(r"\b(can you hear me|are you (?:there|listening|awake)|you there)\b", text):
        return "hearing", ""

    if "who are you" in text or "what's your name" in text or "whats your name" in text or "your name" in text:
        return "identity", ""

    # Knowledge: read articles, learn from case studies, query what was learned
    m = re.match(
        r"^(?:learn from|study|read article|ingest|absorb)\s+(.+)$",
        text,
    )
    if m:
        target = m.group(1).strip()
        # Don't intercept "read file ..." - that's read_file, not learn
        if re.match(r"^(?:file|document|pdf|txt|notes?)\\s+", target, re.IGNORECASE):
            pass  # fall through to read_file
        else:
            return "learn", target

    m = re.match(
        r"^(?:what did you learn|what have you learned|my knowledge|knowledge list|what is in my knowledge)\b",
        text,
    )
    if m:
        return "what_learned", ""

    m = re.match(
        r"^(?:forget|remove|delete|drop)\s+(?:the\s+)?(?:topic|fact|knowledge|memory|that|it)\s*(?:about\s+)?(.+)$",
        text,
    )
    if m:
        return "forget_learned", m.group(1).strip()

    m = re.match(
        r"^(?:ask knowledge|query knowledge|search knowledge|knowledge about|what do you know about)\s+(.+)$",
        text,
    )
    if m:
        return "ask_knowledge", m.group(1).strip()

    # AI bridge: "ask chatgpt how do X and paste it in notepad"
    # Pattern: ask <ai_app> <question> then/and <action> in <target_app>
    m = re.match(
        r"^(?:ask|prompt|tell)\s+(.+?)\s+(?:and|then|,)\s*(?:paste it|copy it|switch to|go to)\s+(.+)$",
        text,
    )
    if m:
        ai_app_and_q = m.group(1).strip()
        target_app = m.group(2).strip()
        # Split ai_app from question: first word(s) until we hit a verb-like word
        ai_words = ai_app_and_q.split()
        # Known AI apps
        ai_names = ("chatgpt", "chat gpt", "claude", "bard", "gemini", "copilot",
                    "bing", "perplexity", "poe", "you.com", "huggingchat")
        ai_app = None
        q_start = 0
        for i in range(min(3, len(ai_words))):
            candidate = " ".join(ai_words[:i + 1])
            if candidate.lower() in ai_names:
                ai_app = candidate
                q_start = i + 1
                break
        if ai_app and q_start < len(ai_words):
            question = " ".join(ai_words[q_start:])
            return "ai_bridge", "%s|||%s|||%s" % (ai_app, question, target_app)

    # AI bridge simple: "ask chatgpt how do X" (ask + wait + copy)
    m = re.match(
        r"^(?:ask|prompt|tell)\s+(.+?)\s+(?:and|then|,)\s*(?:wait|copy|paste)",
        text,
    )
    if m:
        ai_app_and_q = m.group(1).strip()
        ai_words = ai_app_and_q.split()
        ai_names = ("chatgpt", "chat gpt", "claude", "bard", "gemini", "copilot",
                    "bing", "perplexity", "poe", "you.com", "huggingchat")
        ai_app = None
        q_start = 0
        for i in range(min(3, len(ai_words))):
            candidate = " ".join(ai_words[:i + 1])
            if candidate.lower() in ai_names:
                ai_app = candidate
                q_start = i + 1
                break
        if ai_app and q_start < len(ai_words):
            question = " ".join(ai_words[q_start:])
            return "ai_ask_copy", "%s|||%s" % (ai_app, question)

    # App tasks early, on the original casing, so typed words keep their capitals.
    original_bare = re.sub(
        r"^(?:(?:hey|hi|yo|ok|okay)\s+)?apex\b[\s,!.?]*", "",
        original, flags=re.IGNORECASE,
    ).strip()
    original_bare = re.sub(r"[.!?,]+$", "", original_bare).strip()
    if original_bare:
        early_task = parse_app_task(original_bare)
        if early_task:
            return _app_task_classification(early_task)

    # Remembering the user, no config editing required.
    m = re.match(r"^(?:call me|my name is|you can call me)\s+(.+)$", bare)
    if m:
        name = _clean_name(m.group(1))
        if name:
            return "set_name", name
    if re.search(r"\b(?:what's|what is) my name\b|\bdo you know my name\b|\bwho am i\b", bare):
        return "get_name", ""
    m = re.match(
        r"^(?:i live in|i'm from|i am from|i'm based in|i am based in|"
        r"my city is|my hometown is)\s+(.+)$", bare)
    if m:
        city = _clean_city(m.group(1))
        if city:
            return "set_city", city
    if re.search(r"\bwhere do i live\b|\bwhat(?:'s| is) my city\b|\bwhere am i from\b", bare):
        return "get_city", ""

    if bare in ("help", "commands", "what can you do", "what do you do", "abilities",
                "capabilities", "what are your abilities", "i need help", "help me",
                "can you help", "i don't know what to do") or "what can you do" in text \
            or re.fullmatch(r"(?:what|how) do(?:es)? (?:this|it) work", bare):
        return "help", ""

    if bare in ("thank you", "thanks", "thx", "ty", "appreciate it") or bare.startswith(("thank", "thanks")):
        return "thanks", ""

    if bare in ("bye", "goodbye", "good bye", "see ya", "see you", "later", "exit", "quit",
                "shut down", "power off", "i'm done", "im done", "that's all", "thats all"):
        return "bye", ""

    if "joke" in text:
        return "joke", ""

    if re.search(r"\block\b", text) and re.search(r"\b(pc|computer|screen|windows|machine|session)\b", text):
        return "lock", ""

    if re.search(r"\b(system info|specs|specifications|hardware|how much (ram|memory|disk)|disk space)\b", text) or "cpu" in text:
        return "sysinfo", ""
    if re.search(r"\b(what pc do (?:i|you) have|what are my specs|what are the specs|"
                 r"how much (?:memory|ram|disk space) do i have|"
                 r"tell me about my (?:pc|computer|laptop))\b", text):
        return "sysinfo", ""

    # "My PC feels slow" is a memory-hog question in disguise.
    if re.search(r"\b(pc|computer|laptop|system|machine)\b.*\b(slow|lagging|laggy|freezing|frozen|stutter\w*|chugging)\b", text) or \
       re.search(r"\b(slow|lagging|laggy)\b.*\b(pc|computer|laptop|machine)\b", text) or \
       re.search(r"\b(fix|speed up|clean up)\s+(?:my\s+)?(?:pc|computer|laptop)\b", text):
        return "processes", ""

    if re.search(r"\b(running processes|what's running|whats running|task list|list processes|show processes)\b", text) or \
       re.search(r"what(?:'s|s| is)? (?:using|eating) (?:up )?(?:my )?(ram|cpu|memory)\b", text) or \
       re.search(r"\b(why is|why's) (?:my )?(pc|computer|laptop) (?:so )?(slow|laggy)\b", text):
        return "processes", ""

    # Closing apps. Only treat it as a close if we recognize the app, so
    # "close the door" or "stop listening" fall through to normal handling.
    m = re.match(
        r"^(?:please\s+)?(?:close|quit|kill|exit|force[- ]?close|end|shut\s+down|shutdown|"
        r"get rid of|turn off|shut off|disable|kill off)\s+(?:the\s+)?(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if target in ("it", "that", "this", "the same thing", "the app") or _closeable(target):
            return "close", target

    m = re.match(r"^(?:find|locate|where is|where's|where are)\s+(?:the\s+)?file\s+(.+)$", text)
    if m:
        return "find_file", _clean_target(m.group(1))
    m = re.match(r"^(?:find|locate)\s+(?:my\s+)?(.+?)\s+file$", text)
    if m:
        return "find_file", _clean_target(m.group(1))

    m = re.match(r"^read\s+(?:the\s+)?file\s+(.+)$", text)
    if m:
        return "read_file", _clean_target(m.group(1))

    m = re.match(r"^(?:diagnose|troubleshoot|check)\s+(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if target and len(target.split()) <= 4:
            return "diagnose", target

    m = re.match(
        r"^why\s+(?:won't|wont|can't|cant|isn't|isnt|doesn't|doesnt|is|does)\s+(.+?)\s+"
        r"(?:not\s+)?(?:open|opens|work|works|launch|launches|start|starts|run|runs|respond|responding)\b", text)
    if m:
        return "diagnose", _clean_target(m.group(1))

    m = re.match(
        r"^(?:is\s+)?(.+?)\s+(?:isn't|isnt|is not|won't|wont|keeps|keeps on|doesn't|doesnt)\s+"
        r"(?:working|opening|responding|loading|starting|launching|crashing|freezing)\b", text)
    if m:
        return "diagnose", _clean_target(m.group(1))
    m = re.match(r"^(?:is\s+)?(.+?)\s+(?:is\s+)?(?:broken|crashed|frozen|stuck)\b", text)
    if m:
        target = _clean_target(m.group(1))
        if target and len(target.split()) <= 4:
            return "diagnose", target
    m = re.match(r"^(?:fix|repair)\s+(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if re.search(r"\b(pc|computer|laptop)\b", target):
            return "processes", ""
        if target and len(target.split()) <= 4:
            return "diagnose", target

    if "screenshot" in text or "screen shot" in text or "screen capture" in text or \
       re.search(r"\b(?:grab|capture|take)\s+(?:a\s+)?(?:screenshot|screen\s?grab|screen shot)\b", text) or \
       re.search(r"\b(?:screenshot|screen\s?grab)\s+(?:the\s+)?screen\b", text):
        return "screenshot", ""

    if re.search(r"\b(what time|what's the time|what is the time|time is it|current time|time now|got the time|tell me the time)\b", text) or \
       bare in ("time", "the time"):
        return "time", ""

    if re.search(r"\b(what('s| is)? the date|what day is it|today's date|todays date|current date|date today)\b", text) or \
       bare in ("date", "today's date", "the date"):
        return "date", ""

    m = re.match(r"^copy\s+(.+?)\s+(?:to|into)\s+(?:the\s+)?clipboard$", text)
    if m:
        return "clipboard", m.group(1).strip()
    if bare in ("copy that", "copy this", "copy your reply", "copy the last thing",
                "copy your last message", "copy that to clipboard"):
        return "clipboard_last", ""
    m = re.match(r"^copy\s+(.+)$", text)
    if m and len(m.group(1).split()) <= 12:
        return "clipboard", m.group(1).strip()

    m = re.match(
        r"^(?:paste|paste from clipboard|what.?s on clipboard|get clipboard|read clipboard|clipboard contents)$",
        text,
    )
    if m:
        return "clipboard_paste", ""

    if re.search(r"\b(what do you remember|what have you remembered|do you remember|read (?:my |the )?notes|"
                 r"show (?:me )?(?:my |the )?notes|list (?:my |the )?notes|what are my notes|read back (?:my |the )?notes)\b", text):
        return "read_notes", ""

    m = re.match(
        r"^(?:remember|note|make a note|make a note of|take a note|keep in mind|don't forget|dont forget|"
        r"jot|jot down|write down|save this|save that|log|remind me to|remind me that|"
        r"remind me about|"
        r"don't let me forget|dont let me forget)\b\s*(?:that\s+)?(.+)$", text)
    if m:
        return "note", m.group(1).strip()
    if bare in ("save this", "save that", "remember this", "remember that", "note this"):
        return "note", "this"

    # "chrome search cats", "notepad type hello", "open spotify and play jazz"
    parsed_task = parse_app_task(bare)
    if parsed_task:
        return _app_task_classification(parsed_task)

    m = re.match(r"^(?:brainstorm|give me ideas for|ideas for|come up with|invent)\s+(.+)$", text)
    if m:
        return "create", _clean_target(m.group(1))
    m = re.match(r"^write\s+(?:me\s+)?(?:a|an)\s+(poem|story|song|rap)\s+(?:about|on)\s+(.+)$", text)
    if m:
        return "create", "%s about %s" % (m.group(1), _clean_target(m.group(2)))

    # ------ things to watch / listen to (YouTube) ------
    m = re.match(r"^(?:search(?: for)?\s+)?(.+?)\s+(?:on|in)\s+youtube$", text)
    if m:
        return "youtube", _clean_target(m.group(1))
    m = re.match(r"^(?:youtube|yt)\s+(.+)$", text)
    if m:
        return "youtube", _clean_target(m.group(1))
    m = re.match(r"^(?:play|watch|put on|throw on|queue up|listen to|play me)\s+(?:some\s+|the\s+)?(.+)$", text)
    if m:
        return "youtube", _clean_target(m.group(1))

    # ------ local math and unit conversion (no network, instant) ------
    math_candidate = None
    if re.match(r"^(?:what(?:'s| is)|whats|calculate|compute|solve|work out|how much is|"
                r"evaluate|convert|change)\b", text):
        math_candidate = text
    elif re.match(r"^\d", text) and _looks_like_math(text):
        math_candidate = text
    elif re.match(r"^(?:how many|square root|cube root|the square root)\b", text):
        math_candidate = text
    elif re.search(r"\b(?:percent of|percent off|% of|% off)\b", text):
        math_candidate = text
    if math_candidate and _looks_like_math(math_candidate):
        return "math", math_candidate

    # ------ web search, including Siri-ish questions ------
    m = re.match(r"^(?:search(?: the web)?(?: for)?|google|look up|web search)\s+(.+)$", text)
    if m:
        return "search", _clean_target(m.group(1))
    if re.search(r"\b(weather|forecast|temperature outside|is it going to rain|will it rain)\b", text):
        place = re.search(r"\b(?:in|at|for)\s+([a-z][a-z .\-']+)$", text)
        return "weather", place.group(1).strip() if place else ""

    # Definitions use a dictionary; "why/how/explain" go to the thinking brain.
    m = re.match(r"^(?:define|definition of|meaning of|the meaning of)\s+(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if target:
            return "define", target
    m = re.match(r"^what does\s+(.+?)\s+mean$", text)
    if m:
        target = _clean_target(m.group(1))
        if target and target not in ("this", "that", "it", "he", "she", "you"):
            return "define", target
    if re.match(r"^(?:explain|why\b|how does\b|how do\b|how come\b|walk me through|"
                r"what(?:'s| is) the difference between|compare|pros and cons of|"
                r"advantages and disadvantages of)\b", text) and len(text.split()) > 2:
        return "explain", text

    m = re.match(r"^(?:tell me about)\s+(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if target:
            return "answer", target
    m = re.match(r"^(?:what is|what's|what are|who is|who's|who are)\s+(.+)$", text)
    if m:
        target = _clean_target(m.group(1))
        if len(target.split()) >= 2:
            return "answer", target
    if re.match(r"^(?:how (?:tall|old|big|far|long|hot|cold|fast|heavy|deep) (?:is|are|was|were)|"
                r"when (?:was|did|does|will|is)|where (?:is|are|was|were))\b", text):
        return "answer", text

    body = strip_courtesy(bare)
    if not body:
        return "empty", ""

    body = re.sub(r"\s+(?:please|for me|right now)$", "", body, flags=re.IGNORECASE).strip()

    # ------ opening things, said naturally ------
    m = re.match(r"^(?:open|launch|start|fire up|load up|bring up|pull up|show me|take me to|"
                 r"bring me to|get me to|get)\s+(.+)$", body)
    if m:
        return "open", _clean_target(m.group(1))

    m = re.match(r"^run\s+(.+)$", body)
    if m:
        target = _clean_target(m.group(1))
        key = normalize_key(target)
        if key in APPS or key in FOLDERS or key in SITES or _fuzzy_open_target(key)[1]:
            return "open", target
        return "command", target

    m = re.match(r"^execute\s+(?:the\s+)?(?:command\s+)?(.+)$", body)
    if m:
        return "command", _clean_target(m.group(1))

    if re.search(r"\b(thanks|thank you|appreciate)\b", text):
        return "thanks", ""
    if re.match(r"^(see (you|ya)|later|peace)\b", text):
        return "bye", ""

    # No command word needed: infer what they mean from plain speech.
    natural_intent, natural_arg = infer_natural_intent(text, body)
    if natural_intent:
        return natural_intent, natural_arg

    # Plain conversation goes to the keyless brain, not a command error.
    if re.match(
            r"^(?:do you|are you|have you|did you|would you|what do you think|"
            r"tell me something|i feel|i'm feeling|i'm bored|i'm tired|i need you|"
            r"i wonder|i think|i believe|good night|good morning|guess what|let's talk|"
            r"how's your day|how was your day|you're|you are)\b", text):
        return "chat", bare

    # ------ bare target: "crome" or "youtube" means "open crome/youtube" ------
    if len(body.split()) <= 5 and not re.match(
            r"^(?:what|who|why|how|when|where|which)\b", body) and _is_openable(body):
        return "open", body

    return "unknown", body


def _pick(options):
    return random.choice(options)


def _fresh_name(cfg):
    name = (cfg.get("user_name") or "").strip()
    return name


def _maybe_name(cfg, base, chance=0.25):
    name = _fresh_name(cfg)
    if name and random.random() < chance:
        return base + ", " + name
    return base


def joke():
    return _pick([
        "Why do programmers prefer dark mode? Because light attracts bugs.",
        "I told my computer I needed a break. Now it won't stop sending me KitKat ads.",
        "There are two hard things in computing: cache invalidation, naming things, and off-by-one errors.",
        "I would tell you a UDP joke, but you might not get it.",
        "My code doesn't have bugs. It has randomly generated features.",
        "Why was the computer cold? It left its Windows open.",
    ])


def new_context():
    """Small conversation scratchpad so follow-ups like 'open it' make sense."""
    return {
        "last_app": "",
        "last_app_turn": 0,
        "last_query": "",
        "last_topic": "",
        "last_input": "",
        "last_action": None,
        "last_reply": "",
        "pending": None,
        "queue": [],
        "brain_history": [],
        "deep_answer": "",
        "turn": 0,
    }


def _execute_shell(command):
    cmd = str(command).strip()
    if not cmd:
        return "I need a command to run."
    try:
        proc = subprocess.run(
            cmd, shell=True, capture_output=True, text=True, timeout=180, cwd=str(Path.home())
        )
        out = (proc.stdout or "").strip() or (proc.stderr or "").strip()
        if not out:
            return "Ran it. Exit code %d, no output." % proc.returncode
        return "Done. Output:\n" + out[:1500]
    except Exception as exc:
        return "That command fell over: %s" % exc


def _suggest_target(text):
    key = normalize_key(strip_courtesy(str(text)))
    if not key or len(key.split()) > 3:
        return None
    candidates = list(APPS) + list(FOLDERS) + list(SITES)
    match = difflib.get_close_matches(key, candidates, n=1, cutoff=0.6)
    return match[0] if match else None


ACTION_VERBS = {
    "open", "launch", "start", "fire up", "load up", "bring up", "pull up",
    "close", "quit", "kill", "shut down",
    "search", "google", "look up", "web search",
    "play", "watch", "listen to", "put on",
    "type", "write", "enter", "fill in",
    "save", "save as", "export",
    "find", "read", "open file",
    "copy", "paste", "cut",
    "lock", "screenshot", "capture",
    "diagnose", "fix", "troubleshoot",
    "run", "execute", "shell",
    "remember", "note", "jot down", "write down",
    "show", "tell", "ask", "explain",
}


def _extract_actionable_entities(text):
    """Pull app/site/folder names and action verbs out of unclear input.

    Returns (targets, verbs) - targets sorted longest-first so multi-word
    names (google chrome, file explorer) are matched before shorter ones.
    """
    text = str(text or "").strip()
    if not text:
        return [], []
    key = normalize_key(strip_courtesy(text))

    targets = []
    all_targets = sorted(set(
        list(APPS.keys()) + list(FOLDERS.keys()) + list(SITES.keys())),
        key=len, reverse=True)
    remaining = key
    for target in all_targets:
        if not target or len(target) < 2:
            continue
        if target in remaining:
            targets.append(target)
            remaining = remaining.replace(target, " ")

    verbs = []
    for verb in sorted(ACTION_VERBS, key=len, reverse=True):
        vkey = normalize_key(verb)
        if vkey and vkey in key and vkey not in verbs:
            verbs.append(vkey)

    return targets, verbs


def _next_step_hint(intent, arg, ctx):
    """A brief, relevant follow-up suggestion after a successful action."""
    arg = str(arg or "").strip()
    last_app = str(ctx.get("last_app") or "").strip()
    last_query = str(ctx.get("last_query") or "").strip()

    if intent == "open" and arg:
        return " Say 'type hello' or 'save it' to work in %s." % arg
    if intent == "app_task" and last_app:
        return " Say 'type something', 'search cats', or 'play music' to keep going in %s." % last_app
    if intent == "search" and last_query:
        return " Say 'open the first result' or 'search for more about %s'." % last_query
    if intent == "youtube" and last_query:
        return " Say 'play the first video' or 'search for more music'."
    if intent == "close" and last_app:
        return " Say 'open chrome' if you want something else instead."
    return ""


def offline_reply(intent, arg, cfg, ctx=None):
    """Human-sounding response for the offline brain. Performs the action."""
    if ctx is None:
        ctx = new_context()

    # If the semantic layer already answered, return it directly.
    deep_answer = ctx.pop("deep_answer", "")
    deep_intent = ctx.pop("_deep_intent", None)
    if deep_answer:
        if deep_intent and deep_intent != intent and deep_intent not in ("unknown",):
            intent = deep_intent
        if intent in ("answer", "explain", "chat", "define", "math", "unknown",
                      "open", "close", "search", "youtube"):
            ctx["last_query"] = arg or ctx.get("last_topic") or ""
            ctx["last_topic"] = ctx["last_query"]
            ctx["last_action"] = (intent, arg)
            return deep_answer
    elif deep_intent and deep_intent != intent and deep_intent not in ("unknown",):
        intent = deep_intent

    if intent in ("answer", "explain", "define", "math", "chat", "weather"):
        if arg:
            ctx["last_topic"] = arg

    if intent == "greeting":
        return _pick(["Hey.", "Hey there.", "Yo.", "Hey, what's up?", "Morning." if datetime.datetime.now().hour < 12 else "Evening."])

    if intent == "howareyou":
        return _pick([
            "Running smooth. All fans spinning. What do you need?",
            "Pretty good - no error lights on the dashboard. What's up?",
            "Can't complain. What are we doing?",
        ])

    if intent == "hearing":
        return _pick(["Loud and clear.", "Right here - I can hear you.", "Yep, I'm listening."])

    if intent == "identity":
        return ("I'm Apex - your assistant. I open things, search things, take screenshots, "
                "keep notes, do quick math and unit conversions, and generally get stuff done on "
                "this machine. Without a key I can still think through questions with a free web "
                "model; with a key in my config I can do even more.")

    if intent == "set_name":
        name = _clean_name(arg)
        if not name:
            return "I didn't catch a name there. Try 'call me Alex'."
        cfg["user_name"] = name
        save_config(cfg)
        return _pick([
            "Got it - I'll call you %s." % name,
            "%s it is. I'll remember that." % name,
            "Nice. %s from now on." % name,
        ])

    if intent == "get_name":
        name = (cfg.get("user_name") or "").strip()
        if name:
            return "You're %s. You told me earlier." % name
        return "I don't know yet. Say 'call me Alex' and I'll remember."

    if intent == "set_city":
        city = _clean_city(arg)
        if not city:
            return "I didn't catch a city there. Try 'I live in London'."
        cfg["home_city"] = city
        save_config(cfg)
        return _pick([
            "Got it - you're in %s. I'll use that for weather." % city,
            "Noted. %s is home now." % city,
        ])

    if intent == "get_city":
        city = (cfg.get("home_city") or "").strip()
        if city:
            return "You live in %s." % city
        return "I don't know yet. Say 'I live in London' and I'll remember."

    if intent == "help":
        return ("Here's what I can do right now: open apps, folders and sites ('open chrome', 'open downloads', "
                "'youtube'), search the web or YouTube ('search ...', 'play ...'), answer quick questions "
                "('who is ...', 'what is ...', 'why is the sky blue'), look up words ('define ...'), "
                "do math and conversions ('what's 15 percent of 80', '10 km to miles', '100f to c'), "
                "give you the weather ('what's the weather in ...'), "
                "close apps ('close chrome'), take screenshots, keep notes "
                "('remember that ...', 'jot down milk'), copy to the clipboard, lock the PC, report system stats, "
                "find and read files, diagnose apps ('why won't chrome open'), check memory hogs "
                "('my pc feels slow'), and run shell commands with your say-so. "
                "You can chain things too - 'open chrome and search lofi beats'. "
                "Name any installed app and tell me what to do in it - 'open notepad and type hello', "
                "'spotify play metallica', 'terminal run ipconfig'. "
                "Say 'call me Alex' or 'I live in London' and I'll remember. "
                "With a key I also get a problem-solving mode (plan, act, verify) and a "
                "creativity mode (brainstorm, then refine).")

    if intent == "thanks":
        return _pick(["Anytime.", "You got it.", "That's what I'm here for."])

    if intent == "bye":
        return _pick(["Later. I'll be here.", "Alright - catch you in a minute.", "See you. Don't break anything while I'm gone."])

    if intent == "joke":
        return joke()

    if intent == "time":
        now = datetime.datetime.now()
        hour = now.hour % 12 or 12
        ampm = "AM" if now.hour < 12 else "PM"
        return "It's %d:%02d %s on %s." % (hour, now.minute, ampm, now.strftime("%A, %B %d"))

    if intent == "date":
        return "Today is " + datetime.datetime.now().strftime("%A, %B %d, %Y") + "."

    if intent in ("open", "open_confirmed"):
        ok, msg = open_app(arg)
        if ok:
            ctx["last_app"] = arg
            ctx["last_app_turn"] = int(ctx.get("turn", 0) or 0)
            ctx["last_action"] = ("open", arg)
            return _pick(["Done. %s" % msg, "%s" % msg, "On it - %s" % msg[0].lower() + msg[1:]])
        return msg

    if intent == "app_task":
        try:
            task_data = json.loads(arg)
        except Exception:
            return "I couldn't work out that app task."
        return run_app_task(task_data, cfg, ctx)

    if intent == "app_task_confirmed":
        try:
            task_data = json.loads(arg)
        except Exception:
            return "I couldn't work out that app task."
        task_data["confirmed"] = True
        return run_app_task(task_data, cfg, ctx)

    if intent == "close":
        label = _app_label(arg)
        print(dim("  Apex wants to close: %s" % label))
        if cfg.get("confirm_dangerous", True) and not _confirm("Close %s?" % label):
            return "Fair enough - left it running."
        ok, msg = close_app(arg)
        if ok:
            ctx["last_app"] = arg
            ctx["last_action"] = ("close", arg)
        return msg

    if intent == "close_confirmed":
        ok, msg = close_app(arg)
        if ok:
            ctx["last_app"] = arg
            ctx["last_action"] = ("close", arg)
        return msg

    if intent == "search":
        ok, msg = web_search(arg)
        if ok:
            ctx["last_query"] = arg
            ctx["last_action"] = ("search", arg)
        return msg

    if intent == "answer":
        result = web_answer(arg)
        if not result:
            print(dim("  ~ thinking..."))
            result = free_brain(arg, cfg, ctx)
        if not result:
            # Apex doesn't know - autonomously search the web and learn
            print(dim("  I don't know that yet - let me look it up..."))
            result, source = autonomous_learn(arg)
            if result:
                ctx["last_query"] = arg
                ctx["last_topic"] = arg
                ctx["last_action"] = ("answer", arg)
                return result + " I've remembered this for next time."
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("answer", arg)
            return result
        web_search(arg)
        return "I couldn't pull a clean answer, so I opened a search for '%s'." % arg

    if intent == "explain":
        print(dim("  ~ thinking..."))
        result = free_brain(arg, cfg, ctx) or web_answer(arg)
        if not result:
            # Apex doesn't know - autonomously search the web and learn
            print(dim("  I don't know that yet - let me look it up..."))
            result, source = autonomous_learn(arg)
            if result:
                ctx["last_query"] = arg
                ctx["last_topic"] = arg
                ctx["last_action"] = ("explain", arg)
                return result + " I've remembered this for next time."
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("explain", arg)
            return result
        web_search(arg)
        return "My free brain is out of reach, so I opened a search for '%s'." % arg

    if intent == "chat":
        print(dim("  ~ thinking..."))
        result = free_brain(arg or "tell me something interesting", cfg, ctx)
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("chat", arg)
            return result
        return _pick([
            "I'm here - my free brain's taking a break. Ask me again in a minute, or give me a command.",
            "I can't reach the thinking service right now. Try a direct question or a command.",
        ])

    if intent == "math":
        result = math_answer(arg)
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("math", arg)
            return result
        print(dim("  ~ thinking..."))
        result = free_brain(arg, cfg, ctx)
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("math", arg)
            return result
        return "I couldn't work out '%s' - try a simpler calculation." % arg

    if intent == "define":
        result = dictionary_answer(arg) or web_answer("what does %s mean" % arg)
        if not result:
            print(dim("  ~ thinking..."))
            result = free_brain("What does %s mean?" % arg, cfg, ctx)
        if not result:
            # Apex doesn't know - autonomously search the web and learn
            print(dim("  I don't know that yet - let me look it up..."))
            result, source = autonomous_learn("what does %s mean" % arg)
            if result:
                ctx["last_query"] = arg
                ctx["last_topic"] = arg
                ctx["last_action"] = ("define", arg)
                return result + " I've remembered this for next time."
        if result:
            ctx["last_query"] = arg
            ctx["last_action"] = ("define", arg)
            return result
        web_search("define %s" % arg)
        return "I couldn't find a definition for '%s', so I opened a search." % arg

    if intent == "weather":
        place = arg or (cfg.get("home_city") or "").strip()
        result = weather_answer(place, cfg.get("weather_units", "f"))
        if result:
            ctx["last_query"] = place or "weather"
            ctx["last_action"] = ("weather", place)
            return result
        web_search(("weather in %s" % place) if place else "weather")
        return "I couldn't get a clean forecast, so I opened a weather search."

    if intent == "youtube":
        ok, msg = youtube_search(arg)
        if ok:
            ctx["last_query"] = arg
            ctx["last_action"] = ("youtube", arg)
        return msg

    if intent == "screenshot":
        ok, msg = take_screenshot()
        return msg

    if intent == "note":
        if str(arg).strip().lower() in ("this", "that"):
            arg = ctx.get("last_reply") or arg
        ok, _ = write_note(arg)
        if ok:
            return _pick(["Noted.", "Got it - saved that.", "Written down. I won't forget."])
        return "Tried to save that note but the file didn't cooperate."

    if intent == "read_notes":
        body = read_notes()
        if not body:
            return "I don't have any notes from you yet. Say 'remember that ...' and I'll start one."
        return "Here's what I've got:\n" + body

    if intent == "clipboard":
        ok, msg = clipboard_copy(arg)
        return msg

    if intent == "clipboard_paste":
        ok, text = clipboard_paste()
        if ok:
            ctx["last_reply"] = text
            return text
        return text

    if intent == "clipboard_last":
        last = ctx.get("last_reply") or ""
        if not last:
            return "I haven't said anything to copy yet."
        ok, msg = clipboard_copy(last)
        return msg

    if intent == "lock":
        ok, msg = lock_pc()
        return msg

    if intent == "sysinfo":
        ok, msg = system_info()
        return msg

    if intent == "processes":
        ok, msg = running_processes()
        return msg

    if intent == "find_file":
        ok, msg = find_file(arg)
        return msg

    if intent == "read_file":
        ok, msg = read_file(arg)
        return msg

    if intent == "diagnose":
        ok, msg = diagnose_app(arg)
        return msg

    if intent == "create":
        return offline_create(arg)

    if intent == "command":
        print(dim("  Apex wants to run: %s" % arg))
        if not _confirm("This runs a shell command on your PC."):
            return "Fair enough - cancelled."
        return _execute_shell(arg)

    if intent == "command_confirmed":
        return _execute_shell(arg)

    if intent == "confirm":
        return _pick(["Got it.", "Okay.", "Sounds good."])

    if intent == "deny":
        return _pick(["Alright.", "Okay.", "No problem."])

    if intent == "learn" or intent == "read_article":
        url = arg or ""
        m = re.search(r"https?://[^\s]+", url)
        if not m:
            return "Give me a URL to read - like 'read https://example.com/article'."
        url = m.group(0)
        print(dim("  reading %s..." % url))
        title, text = fetch_article(url)
        if not text:
            return "I couldn't read that page - the link may be blocked or empty."
        add_knowledge(title, url, text)
        return "I read '%s' and remembered it. I can answer questions about it anytime." % title

    if intent == "what_learned" or intent == "knowledge_list":
        topics = knowledge_topics()
        if not topics:
            return "I haven't learned anything yet. Say 'read <url>' or 'learn from <url>' to have me study an article or case study."
        if len(topics) <= 8:
            return "I've learned about: %s. Ask me about any of them." % ", ".join(topics)
        return "I've learned about %d things, including: %s." % (len(topics), ", ".join(topics[:8]))

    if intent == "forget_learned":
        removed = remove_knowledge(arg or "")
        if removed:
            return "I've forgotten that topic."
        return "I didn't have that topic saved. Say 'what have you learned' to see my list."

    if intent == "ask_knowledge":
        q = arg or ""
        results = search_knowledge(q)
        if not results:
            return "I haven't learned anything about that yet. Say 'read <url>' to teach me."
        parts = []
        for e in results[:3]:
            parts.append("%s: %s" % (e.get("topic", "untitled"), e.get("content", "")[:250]))
        return "From what I've learned: " + " ".join(parts)

    if intent == "ai_ask_copy":
        parts = str(arg or "").split("|||")
        if len(parts) < 2:
            return "I couldn't work out that AI request."
        ai_app, question = parts[0], parts[1]
        task_data = {
            "app": ai_app,
            "tasks": [
                {"task": "type", "arg": question},
                {"task": "hotkey", "keys": ["enter"], "arg": "enter"},
                {"task": "wait", "seconds": 5.0, "arg": "5"},
                {"task": "hotkey", "keys": ["ctrl", "a"], "arg": "select all"},
                {"task": "hotkey", "keys": ["ctrl", "c"], "arg": "copy"},
            ],
        }
        reply = run_app_task(task_data, cfg, ctx)
        # Try to get what was copied
        ok, text = clipboard_paste()
        if ok and text.strip():
            ctx["last_reply"] = text
            ctx["last_query"] = question
            ctx["last_action"] = ("ai_ask_copy", ai_app)
            return text
        return reply

    if intent == "ai_bridge":
        parts = str(arg or "").split("|||")
        if len(parts) < 3:
            return "I couldn't work out that AI request."
        ai_app, question, target_app = parts[0], parts[1], parts[2]
        # Strip leading "in " from target
        target_app = re.sub(r"^(in|into|to)\s+", "", target_app, flags=re.IGNORECASE).strip()
        task_data = {
            "app": ai_app,
            "tasks": [
                {"task": "type", "arg": question},
                {"task": "hotkey", "keys": ["enter"], "arg": "enter"},
                {"task": "wait", "seconds": 5.0, "arg": "5"},
                {"task": "hotkey", "keys": ["ctrl", "a"], "arg": "select all"},
                {"task": "hotkey", "keys": ["ctrl", "c"], "arg": "copy"},
                {"task": "switch_app", "arg": target_app, "app": target_app},
                {"task": "hotkey", "keys": ["ctrl", "v"], "arg": "paste"},
            ],
        }
        reply = run_app_task(task_data, cfg, ctx)
        ok, text = clipboard_paste()
        if ok and text.strip():
            ctx["last_reply"] = text
            ctx["last_query"] = question
            ctx["last_action"] = ("ai_bridge", ai_app)
            return "I asked %s and pasted the answer into %s." % (ai_app, target_app)
        return reply

    if intent == "unknown":
        spoken = str(arg or "").strip()
        targets, verbs = _extract_actionable_entities(spoken)

        # Resolve pronouns against context before giving up.
        if not spoken or normalize_key(spoken) in PRONOUNS:
            last_topic = ctx.get("last_topic") or ctx.get("last_query") or ""
            last_app = ctx.get("last_app") or ""
            if last_topic:
                spoken = "%s about %s" % (spoken or "tell me", last_topic)
            elif last_app:
                spoken = "open %s" % last_app

        # Try the free brain for multi-word unclear input.
        if re.search(r"[a-zA-Z]", spoken) and len(spoken.split()) >= 2:
            print(dim("  ~ thinking..."))
            result = free_brain(spoken, cfg, ctx)
            if result:
                ctx["last_query"] = spoken
                ctx["last_action"] = ("chat", spoken)
                return result

        # Targeted suggestions based on detected entities.
        if targets:
            target = targets[0]
            if verbs:
                verb = verbs[0]
                return ("I didn't quite catch that - did you mean %s %s? "
                        "Say 'open %s' or just try again." % (verb, target, target))
            return ("I heard %s but I'm not sure what to do with it. "
                    "Say 'open %s' to open it, or tell me what you want me to do with it."
                    % (target, target))

        if verbs:
            verb = verbs[0]
            return ("I heard you want to %s something, but I'm not sure what. "
                    "Say what you want me to %s, like '%s chrome' or '%s spotify'."
                    % (verb, verb, verb, verb))

        suggestion = _suggest_target(spoken)
        if suggestion:
            return ("I didn't quite catch that - did you mean %s? Try 'open %s'."
                    % (suggestion, suggestion))

        return _pick([
            "I didn't catch a command in that. Try 'open chrome', 'close chrome', 'play lofi beats', "
            "or 'what's using my ram'. You can also just ask me something.",
            "That one's past my built-in vocabulary. Say 'help' to see what I can do, "
            "or turn the free brain off in /brain if it's being chatty.",
            "You lost me. Try 'open chrome', 'search roblox scripting', 'take a screenshot', or 'help'.",
        ])

    return "I'm not sure what to do with that yet."


PRONOUNS = {"it", "that", "this", "that one", "the app", "the same", "the same thing", "it again"}


def _looks_actionable(text):
    cleaned = strip_courtesy(re.sub(r"[.!?]+$", "", str(text).lower().strip()))
    if not cleaned:
        return False
    if cleaned.startswith((
        "open ", "launch ", "start ", "fire up ", "load up ", "bring up ", "pull up ",
        "show me ", "take me to ", "bring me to ", "get me to ",
        "close ", "quit ", "kill ", "force close ", "shut down ",
        "search ", "google ", "look up ", "web search ",
        "play ", "watch ", "listen to ", "put on ", "throw on ", "queue up ",
        "remember ", "note ", "jot ", "save ", "remind me ", "write down ", "log ",
        "find file ", "where is the file ", "read file ", "diagnose ", "troubleshoot ",
        "take a screenshot", "screenshot", "grab a screenshot", "capture the screen ",
        "lock ", "what time", "what's the time", "what's the date", "what day",
        "brainstorm ", "come up with ", "give me ideas ",
        "copy ", "run ", "execute ", "system info", "what's using", "my pc ",
        "why won't ", "why isn't ", "fix ",
    )):
        return True
    intent, _ = classify(cleaned)
    return intent not in ("unknown", "empty", "confirm", "deny", "thanks", "bye", "greeting")


def split_compound(text):
    """Split 'open chrome and search cats' into separate instructions.

    Falls back to one instruction when the conjunction is part of the query
    itself, e.g. 'search for rock and roll'.
    """
    raw = str(text).strip()
    pieces = re.split(
        r"\s*(?:;|\.\s+|\s+and\s+then\s+|\s+then\s+|\s+and\s+also\s+|\s+and\s+)\s*",
        raw, flags=re.IGNORECASE,
    )
    pieces = [piece.strip(" ,.;") for piece in pieces if piece.strip(" ,.;")]
    if len(pieces) < 2:
        return [raw]

    merged = []
    for piece in pieces:
        if _looks_actionable(piece):
            merged.append(piece)
        elif merged:
            merged[-1] = merged[-1] + " and " + piece
        else:
            return [raw]
    return merged if len(merged) > 1 else [raw]


def _wants_deep_parse(text, intent, arg, ctx=None):
    """Route ambiguous or conversational input through deep understanding."""
    if (ctx or {}).get("_force_deep_parse"):
        ctx["_force_deep_parse"] = False
        return True
    words = str(text).split()
    # Unknown intent always needs semantic understanding.
    if intent == "unknown":
        return True
    # Chat intent needs a real conversational answer.
    if intent == "chat":
        return True
    # Longer or indirect ACTION phrasing often hides a real meaning.
    # (answer/explain/define/math are handled well by the keyword parser + web/free brain.)
    if len(words) >= 6 and intent in ("search", "youtube", "open", "close"):
        return True
    # Pronouns without context need resolution.
    if intent in ("open", "close", "search", "youtube") and \
            normalize_key(arg) in PRONOUNS and not (ctx or {}).get("last_app"):
        return True
    # Indirect phrasing with a pronoun arg needs context resolution.
    if intent in ("answer", "explain", "define", "math") and             normalize_key(arg) in PRONOUNS and not (ctx or {}).get("last_topic"):
        return True
    return False



def offline_respond_single(text, cfg, ctx):
    intent, arg = classify(text)

    if intent == "empty":
        return ""

    if intent == "app_task":
        try:
            task_data = json.loads(arg)
        except Exception:
            return "I couldn't work out that app task."
        return run_app_task(task_data, cfg, ctx)

    # "type hello" / "press enter" right after opening an app means that app.
    if cfg.get("app_tasks", True) and ctx.get("last_app"):
        follow = parse_followup_task(text, ctx)
        if follow:
            return run_app_task(follow, cfg, ctx)

    # Deep understanding: infer meaning the keyword parser can't see.
    if _wants_deep_parse(text, intent, arg, ctx):
        print(dim("  ~ understanding..."))
        parsed = deep_parse(text, cfg, ctx)
        if parsed:
            intent, arg = parsed["intent"], parsed["arg"]
            if parsed.get("answer"):
                ctx["deep_answer"] = parsed["answer"]
            ctx["_deep_intent"] = intent

    if intent in ("open", "close") and normalize_key(arg) in PRONOUNS:
        arg = ctx.get("last_app") or ctx.get("last_topic") or ""
        if not arg:
            return "I haven't opened anything yet - what should I %s?" % intent

    if intent in ("search", "youtube") and normalize_key(arg) in PRONOUNS:
        arg = ctx.get("last_query") or ctx.get("last_topic") or ""
        if not arg:
            return "Search for what?"

    if intent in ("answer", "explain", "define", "math") and normalize_key(arg) in PRONOUNS:
        arg = ctx.get("last_topic") or ctx.get("last_query") or ""
        if not arg:
            return "What was that about? Give me the subject again."

    if intent == "note" and str(arg).strip().lower() in ("this", "that"):
        arg = ctx.get("last_reply") or ""
        if not arg:
            return "Save what? I don't have a last reply to save."

    if intent == "open" and cfg.get("confirm_fuzzy_open", True):
        score, target = _open_best_match(arg)
        if target and 0.55 <= score < 0.84:
            ctx["pending"] = {"intent": "open_confirmed", "arg": target}
            return "Did you mean %s? Say yes or no." % target

    if intent == "close":
        label = _app_label(arg)
        if cfg.get("confirm_dangerous", True):
            ctx["pending"] = {"intent": "close_confirmed", "arg": arg}
            return "Close %s? Say yes or no." % label
        return offline_reply("close_confirmed", arg, cfg, ctx)

    if intent == "command" and cfg.get("confirm_dangerous", True):
        ctx["pending"] = {"intent": "command_confirmed", "arg": arg}
        return "Run '%s' on your PC? Say yes or no." % arg

    reply = offline_reply(intent, arg, cfg, ctx)
    # Read-only answers are safe to replay with "do that again".
    if intent in ("time", "date", "sysinfo", "processes", "screenshot", "joke", "hearing"):
        ctx["last_action"] = (intent, arg)
    hint = _next_step_hint(intent, arg, ctx)
    if hint:
        reply = reply + hint
    ctx["last_reply"] = reply
    return reply


def offline_respond(text, cfg, ctx=None):
    """Understand a whole utterance: confirmations, follow-ups, chained tasks."""
    if ctx is None:
        ctx = new_context()
    raw = str(text).strip()
    if not raw:
        return ""
    ctx["turn"] = int(ctx.get("turn", 0) or 0) + 1
    previous_input = (ctx.get("last_input") or "").strip()
    ctx["last_input"] = raw
    lowered = re.sub(r"[.!?]+$", "", raw.lower().strip())

    # 1. A yes/no question is on the table.
    if ctx.get("pending"):
        intent, _unused = classify(raw)
        pending = ctx.get("pending")
        if intent == "confirm":
            ctx["pending"] = None
            reply = offline_reply(pending.get("intent"), pending.get("arg"), cfg, ctx)
            queue = ctx.pop("queue", []) or []
            for index, part in enumerate(queue):
                result = offline_respond(part, cfg, ctx)
                if result:
                    reply = (reply + " " + result).strip()
                if ctx.get("pending"):
                    ctx["queue"] = queue[index + 1:]
                    break
            ctx["last_reply"] = reply
            return reply
        if intent == "deny":
            ctx["pending"] = None
            ctx.pop("queue", None)
            reply = _pick(["Alright - cancelled.", "No problem, dropped it.", "Fair enough. Left it alone."])
            ctx["last_reply"] = reply
            return reply
        # They said something else - drop the question and handle the new thing.
        ctx["pending"] = None
        ctx.pop("queue", None)

    # 2. "What did you say?" and "do that again".
    if re.fullmatch(r"(?:what did you (?:say|just say)|say (?:that|it) again|repeat (?:that|it)|come again)", lowered):
        reply = ctx.get("last_reply") or "I haven't said anything yet."
        return reply

    if re.fullmatch(r"(?:do (?:that|it) again|again|repeat that|same again|one more time|do it once more)", lowered):
        action = ctx.get("last_action")
        if not action:
            reply = "Do what again? I haven't done anything yet."
        elif action[0] == "close" and cfg.get("confirm_dangerous", True):
            ctx["pending"] = {"intent": "close_confirmed", "arg": action[1]}
            reply = "Close %s again? Say yes or no." % _app_label(action[1])
        else:
            reply = offline_reply(action[0], action[1], cfg, ctx)
        ctx["last_reply"] = reply
        return reply

    # 2b. Corrections and conversational follow-ups.
    correction = re.match(r"^(?:(?:no|wait|sorry|well)\s+)?(?:actually|i meant|i mean)\s+(.+)$", lowered)
    if correction:
        follow = correction.group(1).strip()
        if previous_input and cfg.get("learn_corrections", True):
            if remember_correction(previous_input, follow):
                print(dim("  (I'll remember that wording next time)"))
        ctx["last_input"] = follow
        reply = offline_respond(follow, cfg, ctx)
        ctx["last_reply"] = reply
        return reply

    about = re.match(r"^what about\s+(.+)$", lowered)
    if about:
        subject = about.group(1).strip()
        last = (ctx.get("last_query") or "").strip()
        question = ("We were talking about %s. Now, what about %s?" % (last, subject)) if last \
            else ("What about %s?" % subject)
        print(dim("  ~ thinking..."))
        result = free_brain(question, cfg, ctx)
        if result:
            ctx["last_query"] = subject
            ctx["last_action"] = ("chat", subject)
            ctx["last_reply"] = result
            return result
        reply = offline_respond(subject, cfg, ctx)
        ctx["last_reply"] = reply
        return reply

    refinement = None
    if re.fullmatch(r"(?:tell me more|more details|go on|elaborate|explain that|say more about it)", lowered):
        refinement = ("Tell me more about: %s", cfg)
    elif re.fullmatch(r"(?:try again|another answer|different answer|say it another way|rephrase|another way)", lowered):
        # Force deep semantic parsing on rephrase.
        ctx["_force_deep_parse"] = True
        refinement = ("Answer this again, differently and more clearly: %s", cfg)
    elif re.fullmatch(r"(?:simpler|simplify|explain like i'm five|explain like i am five|"
                      r"in simple terms|plain english|keep it simple)", lowered):
        simple_cfg = dict(cfg)
        simple_cfg["answer_detail"] = "short"
        refinement = ("Explain this simply, like to a curious ten-year-old: %s", simple_cfg)
    elif re.fullmatch(r"(?:in detail|more depth|go deeper|with examples|give me an example|example please)", lowered):
        detail_cfg = dict(cfg)
        detail_cfg["answer_detail"] = "detailed"
        refinement = ("Give a detailed answer with a concrete example: %s", detail_cfg)

    if refinement:
        last = (ctx.get("last_query") or "").strip()
        if not last:
            reply = "Tell me more about what? Ask me something first."
        else:
            print(dim("  ~ thinking..."))
            reply = free_brain(refinement[0] % last, refinement[1], ctx)
            if reply:
                ctx["last_action"] = ("chat", last)
            else:
                reply = "My free brain is out of reach right now - ask me again in a minute."
        ctx["last_reply"] = reply
        return reply

    if re.fullmatch(r"(?:look it up|look that up|search that|google that|google it|search it)", lowered):
        query = (ctx.get("last_query") or "").strip()
        if not query:
            reply = "Look up what? Give me a subject first."
        else:
            result = web_answer(query)
            if result:
                ctx["last_query"] = query
                ctx["last_action"] = ("answer", query)
                reply = result
            else:
                ok, msg = web_search(query)
                reply = msg if ok else "I couldn't look that up."
        ctx["last_reply"] = reply
        return reply

    # 2c. Turn app tasks on or off by voice.
    app_toggle = re.fullmatch(
        r"(?:(?:turn|switch)\s+(?:the\s+)?app\s*tasks?\s+(on|off)|"
        r"(?:turn|switch)\s+(on|off)\s+(?:the\s+)?app\s*tasks?|"
        r"(enable|disable)\s+(?:the\s+)?app\s*tasks?)",
        lowered,
    )
    if app_toggle:
        choice = next(group for group in app_toggle.groups() if group)
        enabled = choice in ("on", "enable")
        cfg["app_tasks"] = enabled
        save_config(cfg)
        reply = ("App tasks are on - name an app and tell me what to do in it."
                 if enabled else "App tasks are off. I'll only open apps now.")
        ctx["last_reply"] = reply
        return reply

    # 2d. "open chrome and search cats" / "notepad type hello" - one app, one task.
    if cfg.get("app_tasks", True):
        app_task = parse_app_task(raw)
        if app_task:
            reply = run_app_task(app_task, cfg, ctx)
            if reply:
                ctx["last_reply"] = reply
                return reply

    # 3. One breath, several tasks.
    parts = split_compound(raw)
    if len(parts) > 1:
        replies = []
        for index, part in enumerate(parts):
            result = offline_respond(part, cfg, ctx)
            if result:
                replies.append(result)
            if ctx.get("pending"):
                ctx["queue"] = parts[index + 1:]
                break
        reply = " ".join(replies).strip()
        ctx["last_reply"] = reply
        return reply

    # 4. A normal single instruction.
    reply = offline_respond_single(raw, cfg, ctx)
    ctx["last_reply"] = reply
    return reply


# --------------------------------------------------------------------------
# Online brain (OpenAI-compatible chat + tool calling)
# --------------------------------------------------------------------------


SOLVE_SIGNALS = re.compile(
    r"\b(solve|figure out|work out why|find out why|fix|fixing|repair|diagnose|troubleshoot|debug|"
    r"root cause|step by step|plan how|how do i|how can i|get .* (?:working|fixed)|make .* work)\b",
    re.IGNORECASE,
)
CREATE_SIGNALS = re.compile(
    r"\b(brainstorm|ideas? (?:for|about)|idea (?:for|about)|come up with|invent|imagine|creative|"
    r"write (?:me )?(?:a|an) (?:poem|story|song|bio|description|tagline)|name (?:ideas|suggestions)|"
    r"title ideas|slogan|concept)\b",
    re.IGNORECASE,
)


def detect_mode(text):
    """Pick a thinking mode for a message: solve, create, or plain chat."""
    if SOLVE_SIGNALS.search(text):
        return "solve"
    if CREATE_SIGNALS.search(text):
        return "create"
    return "chat"


def _parse_json_object(text):
    """Pull the first JSON object out of a model reply, fences and all."""
    if not text:
        return None
    cleaned = re.sub(r"```[a-zA-Z]*", "", str(text)).replace("```", "").strip()
    start = cleaned.find("{")
    end = cleaned.rfind("}")
    if start == -1 or end <= start:
        return None
    try:
        data = json.loads(cleaned[start:end + 1])
        return data if isinstance(data, dict) else None
    except Exception:
        return None


class Brain:
    def __init__(self, cfg, force_offline=False):
        self.cfg = cfg
        self.history = []
        self.ctx = new_context()
        self.force_offline = force_offline
        if self.cfg.get("chat_memory", True):
            remembered = load_chat_history()
            self.ctx["brain_history"] = remembered
            self.history = [{"role": role, "content": content} for role, content in remembered]

    def online(self):
        return bool(self.cfg.get("api_key")) and not self.force_offline

    def _remember(self, text, reply):
        if not self.cfg.get("chat_memory", True):
            return
        history = list(self.ctx.get("brain_history") or [])
        history.extend([("user", str(text)[:2000]), ("assistant", str(reply)[:2000])])
        self.ctx["brain_history"] = history[-12:]
        self.history = [{"role": role, "content": content}
                        for role, content in self.ctx["brain_history"]]
        save_chat_history(self.ctx["brain_history"])

    def _offline(self, text):
        reply = offline_respond(text, self.cfg, self.ctx)
        self._remember(text, reply)
        return reply

    def _endpoint(self):
        base = (self.cfg.get("base_url") or DEFAULT_CONFIG["base_url"]).rstrip("/")
        if base.endswith("/chat/completions"):
            return base
        return base + "/chat/completions"

    def _system_prompt(self):
        name = (self.cfg.get("user_name") or "").strip()
        who = name if name else "the user"
        now = datetime.datetime.now().strftime("%A, %B %d, %Y, %I:%M %p")
        notes = notes_preview(6)
        return (
            "You are %s, %s's personal assistant living on their Windows PC. You can actually "
            "control the machine through your tools.\n\n"
            "Personality: sharp, warm, casually confident - like a competent friend who happens to "
            "live in the computer. Talk like a real person: contractions, short sentences, light "
            "humor when it fits. Keep replies to 1-3 sentences unless asked for detail. Never say "
            "you are an AI, a model, or mention prompts/tools. Never explain how the user could do "
            "something themselves - just do it.\n\n"
            "Rules:\n"
            "- When asked to do something on the PC, call the right tool, then confirm in one short line.\n"
            "- If a request is genuinely ambiguous in a way that could annoy them, ask one short question.\n"
            "- Dangerous actions already have their own confirmation step; don't lecture.\n"
            "- Use their notes naturally so you feel like you remember them.\n"
            "- Your replies are often spoken aloud, so keep them tight and easy to listen to.\n"
            "- Do not use markdown headings or bullet lists unless they ask for a list.\n\n"
            "Current date and time: %s.\n"
            "Their saved notes: %s\n"
            % (self.cfg.get("assistant_name") or "Apex", who, now, notes)
        )

    def _chat(self, messages, tools=True, temperature=None):
        body = {
            "model": self.cfg.get("model") or DEFAULT_CONFIG["model"],
            "messages": messages,
            "temperature": float(temperature if temperature is not None else self.cfg.get("temperature", 0.7)),
        }
        if tools:
            body["tools"] = tool_schemas()
            body["tool_choice"] = "auto"
        req = urllib.request.Request(
            self._endpoint(),
            data=json.dumps(body).encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "Authorization": "Bearer " + str(self.cfg.get("api_key", "")),
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        return data["choices"][0]["message"]

    def _base_messages(self):
        messages = [{"role": "system", "content": self._system_prompt()}]
        messages.extend(self.history)
        return messages

    def _plain_chat(self, system, user, temperature=0.7):
        messages = [
            {"role": "system", "content": system},
            {"role": "user", "content": user},
        ]
        message = self._chat(messages, tools=False, temperature=temperature)
        return (message.get("content") or "").strip()

    def respond(self, text):
        if not self.online():
            return self._offline(text)

        mode = detect_mode(text) if self.cfg.get("auto_modes", True) else "chat"
        if mode != "chat":
            print(dim("  mode: %s" % mode))

        try:
            if mode == "solve":
                reply = self.solve(text)
            elif mode == "create":
                reply = self.create(text)
            else:
                reply = self._chat_simple(text)
        except urllib.error.HTTPError as exc:
            code = exc.code
            if code in (401, 403):
                hint = "my API key was rejected - check api_key in apex_config.json"
            elif code == 404:
                hint = "that endpoint/model doesn't exist - check base_url and model"
            else:
                hint = "the online brain returned HTTP %d" % code
            print(dim("  (%s)" % hint))
            return self._offline(text)
        except Exception as exc:
            print(dim("  (online brain unreachable: %s)" % str(exc)[:120]))
            return self._offline(text)

        self._remember(text, reply)
        return reply

    def _chat_simple(self, text):
        messages = self._base_messages()
        messages.append({"role": "user", "content": text})
        return self._run_tool_loop(messages)

    # ---- problem solving -------------------------------------------------

    def _make_plan(self, goal):
        system = (
            "You are the planning module for Apex, a Windows desktop assistant. "
            "Break the user's goal into 2 to 5 concrete steps executable on this PC with these "
            "abilities: open apps/folders/sites, web and YouTube search, screenshots, notes, "
            "clipboard, lock, system info, process list, file search, read/write files, "
            "diagnose apps, and shell commands.\n"
            'Return ONLY compact JSON: {"steps":[{"step":"...","done_when":"..."}],"risks":["..."]}. '
            "No prose, no code fences. If the goal is a question rather than an action, use a single "
            "step: answer it clearly."
        )
        raw = self._plain_chat(system, goal, temperature=0.3)
        data = _parse_json_object(raw) or {}
        steps = data.get("steps")
        cleaned = []
        if isinstance(steps, list):
            for item in steps[:6]:
                if isinstance(item, dict) and item.get("step"):
                    cleaned.append({
                        "step": str(item.get("step"))[:200],
                        "done_when": str(item.get("done_when") or "")[:200],
                    })
        if not cleaned:
            return None
        risks = data.get("risks") if isinstance(data.get("risks"), list) else []
        return {"steps": cleaned, "risks": risks}

    def _print_plan(self, plan):
        if not plan or not plan.get("steps"):
            return
        print(dim("  plan:"))
        for index, step in enumerate(plan["steps"], 1):
            print(dim("    %d. %s" % (index, step.get("step", ""))))

    def solve(self, goal):
        print(dim("  ~ thinking it through first..."))
        plan = self._make_plan(goal)
        self._print_plan(plan)

        system = self._system_prompt() + (
            "\n\nYou are now in problem-solving mode. Work through the goal one step at a time. "
            "Check facts with tools before acting. If something fails, diagnose it - never repeat "
            "the same failing action. Report progress in short plain sentences, then finish with "
            "what you actually did and whether it worked."
        )
        if plan:
            system += "\n\nSuggested plan (adjust as needed):\n" + json.dumps(plan)

        messages = [{"role": "system", "content": system}]
        messages.extend(self.history)
        messages.append({"role": "user", "content": goal})

        transcript = []
        reply = self._run_tool_loop(messages, max_rounds=TOOL_ROUND_LIMIT + 2, transcript=transcript)

        print(dim("  ~ checking the outcome..."))
        verdict = self._verify(goal, transcript, reply)
        if verdict and verdict.get("done") is False and verdict.get("fix"):
            print(dim("  ~ missing something - fixing it"))
            messages.append({
                "role": "user",
                "content": ("A self-check says the goal is not fully done. Missing: %s. "
                            "Do this next: %s. Use tools to finish, then report in two sentences."
                            % (verdict.get("missing", "unclear"), verdict.get("fix"))),
            })
            second = self._run_tool_loop(messages, max_rounds=4, transcript=transcript)
            if second:
                reply = second
        return reply

    def _verify(self, goal, transcript, reply):
        actions = "\n".join(transcript[-12:]) if transcript else "(no tool actions)"
        system = (
            "You verify outcomes for a Windows desktop assistant. Given the goal, the actions "
            "taken and their results, and the final reply, decide whether the goal was actually "
            "achieved. If the goal was an informational question, consider it done when the reply "
            "answers it clearly. "
            'Return ONLY JSON: {"done":true|false,"missing":"...","fix":"specific next action or empty"}.'
        )
        user = "GOAL: %s\n\nACTIONS:\n%s\n\nFINAL REPLY:\n%s" % (
            goal, actions[:6000], (reply or "")[:1200])
        raw = self._plain_chat(system, user, temperature=0.2)
        parsed = _parse_json_object(raw)
        if not parsed or "done" not in parsed:
            return {"done": True}
        return parsed

    # ---- creativity ------------------------------------------------------

    def create(self, brief):
        print(dim("  ~ diverging - generating raw ideas..."))
        ideas = self._plain_chat(
            "You are Apex's creative engine. Generate 10 genuinely distinct ideas for the brief. "
            "Cross genres and domains, avoid the first obvious answer and all cliches. "
            "One idea per line, no numbering, no commentary.",
            brief,
            temperature=float(self.cfg.get("creative_temperature", 0.95)),
        )
        lines = []
        for line in ideas.splitlines():
            line = re.sub(r"^\s*(?:\d+[.)]|[-*])\s*", "", line).strip()
            if line:
                lines.append(line)
        if lines:
            print(dim("  ideas considered:"))
            for line in lines[:8]:
                print(dim("    - %s" % line[:110]))

        print(dim("  ~ converging - choosing the strongest..."))
        final = self._plain_chat(
            "You are Apex's creative director. From the candidate ideas, pick the strongest 3. "
            "For each, one line: the idea, then why it works. Then develop the single best one into "
            "a concrete, usable concept in under 150 words. Be specific, no cliches, no markdown headings.",
            "BRIEF: %s\n\nCANDIDATES:\n%s" % (brief, ideas[:4000]),
            temperature=0.8,
        )
        return final or "I couldn't land on anything solid there - give me a tighter brief."

    def _run_tool_loop(self, messages, max_rounds=TOOL_ROUND_LIMIT, transcript=None):
        for _ in range(max_rounds):
            message = self._chat(messages)
            messages.append(message)
            calls = message.get("tool_calls") or []
            if not calls:
                content = message.get("content") or ""
                return content.strip() or "Done."

            for call in calls:
                fn = call.get("function") or {}
                name = fn.get("name") or ""
                raw_args = fn.get("arguments") or "{}"
                try:
                    args = json.loads(raw_args) if isinstance(raw_args, str) else dict(raw_args)
                except Exception:
                    args = {}
                result = run_tool(name, args, self.cfg)
                if transcript is not None:
                    transcript.append("tool %s(%s) -> %s" % (
                        name, json.dumps(args)[:200], json.dumps(result)[:300]))
                messages.append({
                    "role": "tool",
                    "tool_call_id": call.get("id") or name,
                    "content": json.dumps(result),
                })
        return "Okay - that took more steps than I wanted, so I stopped there. Ask me again and I'll finish it."


# --------------------------------------------------------------------------
# Voice: spoken replies + microphone instructions
# --------------------------------------------------------------------------

VOICE_INSTALL_HINT = "python -m pip install SpeechRecognition sounddevice numpy"
NEURAL_VOICE_DEFAULT = "en-US-AvaMultilingualNeural"
AVA_WAKE_RE = re.compile(
    r"^(?:(?:hi|hey|hello|yo|ok|okay)\s+)?"
    r"(?:(?:open|launch|start|wake)\s+(?:up\s+)?)?"
    r"(?:ava|apex)"
    r"(?:\s+(?:wake\s+up|up|now|please))?"
    r"\b[\s,!.?]*$", re.IGNORECASE
)
AVA_OPEN_RE = re.compile(
    r"^(?:open|launch|start|wake)\s+(?:up\s+)?(?:ava|apex)\b[\s,!.?]*$",
    re.IGNORECASE,
)
AVA_GREETING = "Hey, I'm here. What do you need?"
AVA_READY = "Ready. Mic on, Ava's voice is warm, and I'm listening."
NEURAL_INSTALL_HINT = "python -m pip install edge-tts miniaudio"


class Voice:
    """Human-sounding Edge neural speech, with pyttsx3 / Windows SAPI as fallbacks."""

    def __init__(self, output_enabled=False, input_enabled=False, rate=0, beeps=True, voice_name="",
                 engine="auto", neural_voice=NEURAL_VOICE_DEFAULT):
        self.output_enabled = bool(output_enabled)
        self.input_enabled = bool(input_enabled)
        self.rate = int(rate)
        self.beeps = bool(beeps)
        self.voice_name = str(voice_name or "").strip()
        self.engine_mode = str(engine or "auto").strip().lower()
        if self.engine_mode not in ("auto", "neural", "sapi"):
            self.engine_mode = "auto"
        self.neural_voice = str(neural_voice or NEURAL_VOICE_DEFAULT).strip()
        self.engine = None
        self._engine_tried = False
        self._stt = None
        self._stt_failed = False
        self._hint_shown = False
        self._sapi_voice = None
        self._sapi_voice_checked = False
        self._stt_blocked_until = 0.0
        self._stt_last_warning = 0.0
        self._neural_ready = None
        self._neural_blocked_until = 0.0
        self._neural_warned = False
        self._audio_cache = {}
        if self.output_enabled:
            self._init_tts()

    # ---- text to speech --------------------------------------------------

    def _init_tts(self):
        if self._engine_tried:
            return
        self._engine_tried = True
        try:
            import pyttsx3  # type: ignore
            self.engine = pyttsx3.init()
            self.engine.setProperty("rate", 185)
        except Exception:
            self.engine = None  # SAPI fallback handles it

    # ---- natural neural voice (Edge TTS) --------------------------------

    def neural_available(self):
        """True when the optional natural-voice packages are installed."""
        if self.engine_mode == "sapi":
            return False
        if self._neural_ready is not None:
            return self._neural_ready
        try:
            import edge_tts  # noqa: F401
            import miniaudio  # noqa: F401
            import numpy  # noqa: F401
            import sounddevice  # noqa: F401
            self._neural_ready = True
        except Exception:
            self._neural_ready = False
        return self._neural_ready

    def _neural_rate(self):
        """Map the -10..10 SAPI rate onto Edge TTS percentages."""
        percent = max(-50, min(100, int(self.rate) * 6))
        return "%+d%%" % percent

    def describe_engine(self):
        if self.neural_available():
            label = re.sub(r"^en-[A-Za-z]+-", "", self.neural_voice)
            label = re.sub(r"MultilingualNeural$", "", label)
            label = re.sub(r"Neural$", "", label)
            return "natural neural voice (%s)" % label
        return "Windows SAPI (built in)"

    def _synth_neural(self, text, mark_failure=True):
        """Synthesize and decode speech into memory. Returns (samples, rate) or None."""
        key = str(text).strip().lower()
        cached = self._audio_cache.get(key)
        if cached is not None:
            return cached
        if not self.neural_available():
            return None
        if mark_failure and time.time() < self._neural_blocked_until:
            return None
        path = Path(tempfile.gettempdir()) / ("apex_voice_%d_%d.mp3" % (os.getpid(), time.time_ns()))
        try:
            import asyncio
            import edge_tts
            import miniaudio
            import numpy as np

            communicate = edge_tts.Communicate(
                text, self.neural_voice, rate=self._neural_rate(),
                connect_timeout=4, receive_timeout=15,
            )
            if hasattr(communicate, "save_sync"):
                communicate.save_sync(str(path))
            else:
                asyncio.run(communicate.save(str(path)))
            decoded = miniaudio.decode_file(
                str(path),
                output_format=miniaudio.SampleFormat.SIGNED16,
                nchannels=1,
                sample_rate=24000,
            )
            result = (np.frombuffer(decoded.samples, dtype=np.int16), decoded.sample_rate)
            self._audio_cache[key] = result
            if len(self._audio_cache) > 40:
                for stale in list(self._audio_cache)[:10]:
                    self._audio_cache.pop(stale, None)
            return result
        except Exception as exc:
            if mark_failure:
                self._neural_blocked_until = time.time() + 300.0
            if not self._neural_warned:
                self._neural_warned = True
                print(dim("  (natural voice unavailable: %s - using Windows speech)"
                          % str(exc)[:110]))
            return None
        finally:
            try:
                path.unlink()
            except Exception:
                pass

    def warm_phrase(self, text):
        """Pre-synthesize a phrase so the first spoken reply has zero network lag."""
        if not self.output_enabled or self.engine_mode == "sapi":
            return False
        return self._synth_neural(text, mark_failure=False) is not None

    def _play_samples(self, samples_and_rate):
        try:
            import sounddevice as sd
            samples, rate = samples_and_rate
            sd.play(samples, rate)
            sd.wait()
            return True
        except Exception:
            return False

    def _play_samples_interruptible(self, samples_and_rate):
        """Play audio but stop if a key is pressed (so the user can barge in)."""
        try:
            import sounddevice as sd
            import msvcrt
            samples, rate = samples_and_rate
            sd.play(samples, rate)
            # Poll while playing; any keypress stops playback.
            while sd.get_stream().active:
                if msvcrt.kbhit():
                    msvcrt.getch()
                    sd.stop()
                    return True
                time.sleep(0.05)
            return True
        except Exception:
            return False

    def _speak_neural_interruptible(self, text):
        """Play cached/synthesized neural speech, interruptible by keypress."""
        if not self.neural_available() or time.time() < self._neural_blocked_until:
            cached = self._audio_cache.get(str(text).strip().lower())
            if cached is None:
                return False
            return self._play_samples_interruptible(cached)
        audio = self._synth_neural(text)
        if audio is None:
            return False
        return self._play_samples_interruptible(audio)

    def _speak_neural(self, text):
        """Play cached/synthesized neural speech. False = fall back to SAPI."""
        if not self.neural_available() or time.time() < self._neural_blocked_until:
            cached = self._audio_cache.get(str(text).strip().lower())
            if cached is None:
                return False
            return self._play_samples(cached)
        audio = self._synth_neural(text)
        if audio is None:
            return False
        return self._play_samples(audio)

    def _pick_sapi_voice(self):
        """Choose the most natural installed Windows voice, once."""
        if self._sapi_voice_checked:
            return self._sapi_voice
        self._sapi_voice_checked = True
        if self.voice_name:
            self._sapi_voice = self.voice_name
            return self._sapi_voice
        try:
            script = (
                "Add-Type -AssemblyName System.Speech;"
                "$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
                "foreach($v in $s.GetInstalledVoices()){"
                "if($v.Enabled){$v.VoiceInfo.Name}}"
            )
            result = subprocess.run(
                ["powershell", "-NoProfile", "-Command", script],
                capture_output=True, text=True, timeout=30, **_no_window_kwargs()
            )
            names = [line.strip() for line in (result.stdout or "").splitlines() if line.strip()]
            preferences = ("aria", "jenny", "zira", "eva", "hazel", "susan", "samantha",
                           "michelle", "david", "mark", "guy")
            for preference in preferences:
                for name in names:
                    if preference in name.lower():
                        self._sapi_voice = name
                        return self._sapi_voice
        except Exception:
            pass
        self._sapi_voice = ""
        return self._sapi_voice

    def _speak_sapi(self, text):
        safe = str(text).replace("'", "''").replace("\r", " ").replace("\n", " ")[:1200]
        voice = self._pick_sapi_voice()
        select = "$s.SelectVoice('%s');" % voice.replace("'", "''") if voice else ""
        script = (
            "Add-Type -AssemblyName System.Speech;"
            "$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
            "$s.Rate=%d;%s$s.Speak('%s')" % (self.rate, select, safe)
        )
        result = subprocess.run(
            ["powershell", "-NoProfile", "-Command", script],
            capture_output=True, text=True, timeout=90, **_no_window_kwargs()
        )
        return result.returncode == 0

    def _speak_sapi_interruptible(self, text):
        """Speak via SAPI but stop if a key is pressed."""
        import msvcrt
        safe = str(text).replace("'", "''").replace("\r", " ").replace("\n", " ")[:1200]
        voice = self._pick_sapi_voice()
        select = "$s.SelectVoice('%s');" % voice.replace("'", "''") if voice else ""
        script = (
            "Add-Type -AssemblyName System.Speech;"
            "$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
            "$s.Rate=%d;%s$s.Speak('%s')" % (self.rate, select, safe)
        )
        proc = subprocess.Popen(
            ["powershell", "-NoProfile", "-Command", script],
            capture_output=True, text=True, **_no_window_kwargs()
        )
        try:
            while proc.poll() is None:
                if msvcrt.kbhit():
                    msvcrt.getch()
                    proc.terminate()
                    try:
                        proc.wait(timeout=3)
                    except Exception:
                        proc.kill()
                    return True
                time.sleep(0.05)
            return proc.returncode == 0
        except KeyboardInterrupt:
            proc.terminate()
            try:
                proc.wait(timeout=3)
            except Exception:
                proc.kill()
            raise

    def _speakable(self, text):
        """Shorten long or formatted text so spoken replies stay Siri-tight."""
        clean = re.sub(r"[*_#`>]+", "", str(text))
        clean = re.sub(r"https?://\S+", "a link", clean)
        clean = re.sub(r"\s+", " ", clean).strip()
        clean = clean.replace(" | ", ", ").replace("|", ", ")
        clean = clean.replace("°F", " degrees Fahrenheit").replace("°C", " degrees Celsius")
        for unit, spoken in (("TB", "terabytes"), ("GB", "gigabytes"),
                             ("MB", "megabytes"), ("KB", "kilobytes")):
            clean = re.sub(r"\b(\d+(?:\.\d+)?)\s*%s\b" % unit, r"\1 " + spoken, clean)
        if len(clean) <= 380:
            return clean
        sentences = re.split(r"(?<=[.!?])\s+", clean)
        summary = ""
        for sentence in sentences:
            if len(summary) + len(sentence) > 380:
                break
            summary = (summary + " " + sentence).strip()
        if not summary:
            summary = clean[:380].rsplit(" ", 1)[0]
        return summary + " The rest is on screen."

    def _beep(self, pitch, milliseconds=60):
        if not self.beeps:
            return
        try:
            import winsound
            winsound.Beep(int(pitch), int(milliseconds))
        except Exception:
            pass

    def say(self, text):
        if not self.output_enabled:
            return
        clean = self._speakable(text)
        if not clean:
            return
        # Natural neural voice first; everything below is the offline fallback.
        if self._speak_neural_interruptible(clean):
            return
        if self.engine is None:
            self._init_tts()
        if self.engine is not None:
            try:
                self.engine.say(clean)
                self.engine.runAndWait()
                return
            except KeyboardInterrupt:
                try:
                    self.engine.stop()
                except Exception:
                    pass
                return
            except Exception:
                self.engine = None
        try:
            if not self._speak_sapi_interruptible(clean):
                raise RuntimeError("SAPI returned nonzero")
        except KeyboardInterrupt:
            return
        except Exception:
            self.output_enabled = False
            print(dim("  (speech output failed - voice replies turned off)"))

    # ---- speech to text --------------------------------------------------

    def stt_available(self):
        try:
            import speech_recognition  # noqa: F401
        except Exception:
            return False
        try:
            import pyaudio  # noqa: F401
            return True
        except Exception:
            pass
        try:
            import sounddevice  # noqa: F401
            import numpy  # noqa: F401
            return True
        except Exception:
            return False

    def _ensure_stt(self):
        if self._stt is not None:
            return self._stt
        if self._stt_failed:
            return None
        try:
            import speech_recognition as sr  # type: ignore
            self._stt = sr
            return sr
        except Exception:
            self._stt_failed = True
            if not self._hint_shown:
                print(dim("  (voice input needs: %s)" % VOICE_INSTALL_HINT))
                self._hint_shown = True
            return None

    def listen(self, max_seconds=8.0, quiet=False):
        if not self.input_enabled:
            return None
        if time.time() < self._stt_blocked_until:
            time.sleep(1.0)  # back off quietly instead of spinning the wake loop
            return None
        sr = self._ensure_stt()
        if sr is None:
            return None
        try:
            if not quiet:
                self._beep(880, 60)
            audio = self._record_pyaudio(sr, max_seconds, quiet)
            if audio is None:
                audio = self._record_sounddevice(sr, max_seconds, quiet)
            if audio is None:
                return None
            if not quiet:
                self._beep(620, 55)
            if not quiet:
                print(dim("  transcribing..."))
            recognizer = sr.Recognizer()
            return recognizer.recognize_google(audio, language="en-US")
        except sr.UnknownValueError:
            return None
        except sr.RequestError:
            self._stt_blocked_until = time.time() + 20.0
            now = time.time()
            if now - self._stt_last_warning > 60:
                self._stt_last_warning = now
                print(dim("  (speech service unreachable - transcription needs internet)"))
            return None
        except KeyboardInterrupt:
            return None
        except Exception as exc:
            print(dim("  (mic hiccup: %s)" % str(exc)[:100]))
            return None

    def _record_pyaudio(self, sr, max_seconds, quiet=False):
        try:
            import pyaudio  # noqa: F401
        except Exception:
            return None
        try:
            recognizer = sr.Recognizer()
            with sr.Microphone() as source:
                if not quiet:
                    print(dim("  listening..."))
                recognizer.adjust_for_ambient_noise(source, duration=0.12)
                return recognizer.listen(
                    source,
                    timeout=2.5 if quiet else 6,
                    phrase_time_limit=max_seconds,
                )
        except Exception:
            return None

    def _record_sounddevice(self, sr, max_seconds, quiet=False):
        try:
            import numpy as np
            import sounddevice as sd
        except Exception:
            if not self._hint_shown:
                print(dim("  (voice input needs: %s)" % VOICE_INSTALL_HINT))
                self._hint_shown = True
            return None

        block = 1600  # 0.1 s at 16 kHz

        def record_at(rate):
            with sd.InputStream(samplerate=rate, channels=1, dtype="int16") as stream:
                # quick noise-floor calibration
                ambient = []
                start = time.time()
                while time.time() - start < 0.15:
                    data, _overflow = stream.read(block)
                    ambient.append(float(np.sqrt(np.mean(np.square(data.astype(np.float64))))))
                noise = sum(ambient) / max(len(ambient), 1)
                threshold = min(max(220.0, noise * 2.5), 1200.0)
                if not quiet:
                    print(dim("  listening..."))
                chunks = []
                speaking = False
                silence_since = None
                start = time.time()
                while time.time() - start < max_seconds:
                    data, _overflow = stream.read(block)
                    chunks.append(data.copy())
                    rms = float(np.sqrt(np.mean(np.square(data.astype(np.float64)))))
                    if rms > threshold:
                        speaking = True
                        silence_since = None
                    elif speaking:
                        if silence_since is None:
                            silence_since = time.time()
                        elif time.time() - silence_since > 0.5:
                            break
                if not speaking:
                    return None
                raw = b"".join(chunk.tobytes() for chunk in chunks)
                return sr.AudioData(raw, rate, 2)

        try:
            return record_at(16000)
        except Exception:
            try:
                return record_at(44100)
            except Exception as exc:
                print(dim("  (couldn't open the mic: %s)" % str(exc)[:100]))
                self._stt_blocked_until = time.time() + 30.0
                return None


# --------------------------------------------------------------------------
# REPL
# --------------------------------------------------------------------------


def slow_print(text):
    if not _USE_COLOR or len(text) > 320:
        print(text)
        return
    for ch in text:
        sys.stdout.write(ch)
        sys.stdout.flush()
        time.sleep(0.0035)
    sys.stdout.write("\n")


def say(text, cfg, voice=None):
    label = cyan((cfg.get("assistant_name") or "Apex") + "  ")
    print(label, end="")
    if cfg.get("typing_effect", True):
        slow_print(text)
    else:
        print(text)
    if voice is not None:
        voice.say(text)


def is_ava_wake(text):
    """True for 'hi ava', 'open ava', 'ava' and similar instant wake phrases."""
    return bool(AVA_WAKE_RE.match(str(text or "").strip()))


def is_open_ava_wake(text):
    """True for 'open ava' / 'launch ava' - the full-boot wake phrase."""
    return bool(AVA_OPEN_RE.match(str(text or "").strip()))


def self_setup(cfg, voice=None):
    """Turn everything on, warm Ava, and report that Apex is ready.

    Used by the 'open ava' wake phrase so the assistant can set itself up
    on demand: mic, spoken replies, always-listening, voice cache and the
    same readiness check the startup screen does.
    """
    changed = False
    for key, value in (("voice", True), ("voice_input", True),
                       ("voice_output", True), ("wake_mode", True),
                       ("hands_free", True)):
        if not cfg.get(key):
            cfg[key] = value
            changed = True
    if changed:
        save_config(cfg)

    if voice is not None:
        voice.input_enabled = True
        voice.output_enabled = True
        voice._init_tts()
        engine = voice.describe_engine()
        stt_ok = voice.stt_available()
    else:
        engine = "voice"
        stt_ok = True

    brain = "free brain"
    if (cfg.get("api_key") or "").strip():
        brain = "online brain"
    elif not cfg.get("free_brain", True):
        brain = "built-in smarts"

    if not stt_ok:
        return ("Ready, but I can't hear you yet - speech-to-text needs: %s"
                % VOICE_INSTALL_HINT)
    return "Ready. Mic on, %s, %s, and I'm listening." % (engine, brain)


def _keyboard_waiting():
    """True when a key has been pressed, so voice mode can hand back to typing."""
    try:
        import msvcrt
        return bool(msvcrt.kbhit())
    except Exception:
        return False


BANNER = r"""
   _    ____  _______  __
  / \  |  _ \| ____\ \/ /
 / _ \ | |_) |  _|  \  /
/ ___ \|  __/| |___ /  \
/_/   \_\_|   |_____/_/\_\
"""


def print_help():
    print("""
Just talk - no command words needed
  "I need chrome"                                  opens Chrome
  "let's use spotify" / "get me to downloads"      opens apps, sites, folders
  "get rid of chrome" / "turn off spotify"         closes a running app (asks first)
  "find me info on quantum computing"              searches the web
  "some lofi beats" / "I want to hear some jazz"   YouTube search
  "grab a pic of the screen"                       saves a screenshot
  "keep that in mind to call mom"                  saves a note
  "what do you remember"                           reads your notes back
  "where did I put my report.docx"                 finds a file
  "chrome keeps crashing"                          app troubleshooting
  "what's using my ram" / "my PC feels slow"       top memory-hungry processes
  "what's the weather (in <place>)"                spoken forecast
  "what is / who is / tell me about <thing>"       instant web answer
  "define <word>" / "what does <word> mean"        dictionary lookup
  "why ..." / "how ..." / "explain <thing>"        free-brain explanation
  "15% of 80", "10 km to miles", "100f to c"       instant math, no network
  "call me <name>" / "I live in <city>"            remembered for later
  "put that on my clipboard"                       clipboard
  "paste from clipboard"                           paste
  "lock the screen"                                locks Windows
  "how much memory do I have"                      CPU / RAM / disk
  "do an ipconfig"                                 runs a shell command (asks first)

  Old command words still work too ("open chrome", "play jazz"), but you never
  need them. Apex also handles typos ("crome", "opne"), politeness, "open it",
  "do that again", "actually...", "I meant...", and chained requests like
  "I need chrome and some lofi beats".
  Follow-ups: "tell me more", "what about X", "look it up".
  Corrections like "I meant X" are remembered for next time, and weak
  guesses get a "did you mean?" check before Apex acts.

Free brain (no API key needed)
  /brain on|off      toggle the keyless web model that answers real questions
  Needs internet, but no signup or key. Also powers deep understanding:
  indirect phrasing like "that thing is driving me nuts, get it off my screen"
  is resolved into the right action using what you said before.
  Built-in math, conversions, dictionary and instant answers work without it.

Thinking modes (online brain)
  Ask normally and Apex picks one automatically:
    - problem solving: "fix chrome", "figure out why...", "plan how to..."
        (he plans, uses tools, verifies, and repairs if something's missing)
    - creativity: "brainstorm...", "ideas for...", "write a story about..."
        (he generates a broad set, then narrows to the strongest concept)
  /solve <goal>      force a full plan/act/verify run
  /create <brief>    force a diverge/converge creative pass
  /modes on|off      toggle automatic mode picking

Local commands
  /help              this list
  /name <name>       what Apex should call you
  /ask <question>    ask anything - full detailed ChatGPT-style answer
  /detail short|balanced|detailed   control answer length
  /brain on|off      keyless web brain for real questions
  /notes             show saved notes
  /config            show config path and settings
  /clear             forget this conversation and saved chat memory
  /quit              exit

  Apex remembers your chats between sessions. Ask follow-ups like
  "try again", "simpler", "in detail", "give me an example".

Voice
  /voice on          mic instructions + spoken replies + always-listening
  /voice in          mic instructions only
  /voice out         spoken replies only
  /voice off         all voice off
  /voice test        hear the current voice
  /wake on           listen continuously, like a voice assistant
  /wake off          stop listening; press Enter to talk or just type
  /hands-free on     listen after each answer only (no continuous mic)
  /listen            talk one instruction right now
  Say "hi Ava" to wake him instantly - voice turns on and he answers from a
  pre-warmed clip with no model call or delay. "hey Ava" and "Ava" work too.
  Say "open Ava" and he sets himself up fully - mic, Ava's voice, the brain
  and always-listening - then confirms "Ready" and starts listening.
  Say "Apex, ..." to get his attention, or just talk.
  Say "stop listening" to go back to the keyboard.
  Mic needs: python -m pip install SpeechRecognition sounddevice numpy
  Natural voice: python -m pip install edge-tts miniaudio
  Speech falls back to built-in Windows voices when offline.

Tip: Apex thinks for free out of the box. Add an API key in apex_config.json
only if you want deeper planning, tool use and real creativity.
""".strip())


def handle_slash(cmd, cfg, brain, voice):
    parts = cmd.strip().split(" ", 1)
    name = parts[0].lower()
    arg = parts[1].strip() if len(parts) > 1 else ""

    if name in ("/quit", "/exit"):
        return "quit"
    if name == "/help":
        print_help()
        return "handled"
    if name == "/name":
        if arg:
            cfg["user_name"] = arg
            save_config(cfg)
            say("Alright, %s it is." % arg, cfg, voice)
        else:
            say("What should I call you? Use /name <name>.", cfg, voice)
        return "handled"
    if name == "/voice":
        mode = arg.lower()
        if mode == "test":
            if not voice.output_enabled:
                voice.output_enabled = True
            say("Hey. This is the voice I'll use. If it sounds good, just talk normally.", cfg, voice)
            print(dim("  voice engine: %s" % voice.describe_engine()))
            return "handled"
        if mode in ("on", "off", "in", "out"):
            if mode == "on":
                cfg["voice"] = cfg["voice_input"] = cfg["voice_output"] = True
                cfg["wake_mode"] = True
            elif mode == "off":
                cfg["voice"] = cfg["voice_input"] = cfg["voice_output"] = False
                cfg["hands_free"] = False
                cfg["wake_mode"] = False
            elif mode == "in":
                cfg["voice"] = False
                cfg["voice_input"] = True
                cfg["voice_output"] = False
            else:
                cfg["voice"] = False
                cfg["voice_input"] = False
                cfg["voice_output"] = True
                cfg["wake_mode"] = False
            save_config(cfg)
            voice.input_enabled = bool(cfg["voice"] or cfg["voice_input"])
            voice.output_enabled = bool(cfg["voice"] or cfg["voice_output"])
            if voice.output_enabled:
                voice._init_tts()
            labels = {"on": "mic and spoken replies", "off": "off",
                      "in": "mic input only", "out": "spoken replies only"}
            say("Voice mode: %s." % labels[mode], cfg, voice)
            if voice.output_enabled:
                print(dim("  voice engine: %s" % voice.describe_engine()))
            if voice.input_enabled and not voice.stt_available():
                print(dim("  mic transcription needs: %s" % VOICE_INSTALL_HINT))
            if voice.input_enabled:
                if cfg.get("wake_mode", True):
                    print(dim("  always-listening is on - just talk. /wake off switches to keyboard."))
                else:
                    print(dim("  press Enter on an empty line and talk, or /wake on for hands-free"))
        else:
            if voice.input_enabled and voice.output_enabled:
                state = "on"
            elif voice.input_enabled:
                state = "in"
            elif voice.output_enabled:
                state = "out"
            else:
                state = "off"
            say("Voice is %s. Use /voice on, /voice off, /voice in (mic only) or /voice out (speech only)."
                % state, cfg, voice)
            print(dim("  voice engine: %s" % voice.describe_engine()))
        return "handled"
    if name == "/wake":
        if arg.lower() in ("on", "off"):
            if arg.lower() == "on":
                cfg["wake_mode"] = True
                cfg["voice_input"] = True
                voice.input_enabled = True
                save_config(cfg)
                if not voice.stt_available():
                    print(dim("  mic transcription needs: %s" % VOICE_INSTALL_HINT))
                say("Always-listening on. Just talk - or say 'open Ava' to set everything up.", cfg, voice)
            else:
                cfg["wake_mode"] = False
                save_config(cfg)
                say("Always-listening off. Press Enter to talk, or just type.", cfg, voice)
        else:
            say("Use /wake on or /wake off. Currently %s."
                % ("on" if cfg.get("wake_mode", True) else "off"), cfg, voice)
        return "handled"
    if name == "/hands-free":
        if arg.lower() in ("on", "off"):
            if arg.lower() == "on":
                cfg["hands_free"] = True
                cfg["voice_input"] = True
                voice.input_enabled = True
                save_config(cfg)
                if not voice.stt_available():
                    print(dim("  mic transcription needs: %s" % VOICE_INSTALL_HINT))
                say("Hands-free on. After each answer I'll listen for your next instruction. "
                    "Say 'stop listening' whenever you want it to stop.", cfg, voice)
            else:
                cfg["hands_free"] = False
                save_config(cfg)
                say("Hands-free off.", cfg, voice)
        else:
            say("Use /hands-free on or /hands-free off. Currently %s."
                % ("on" if cfg.get("hands_free") else "off"), cfg, voice)
        return "handled"
    if name in ("/listen", "/talk"):
        if not voice.input_enabled:
            say("Voice input is off. Use /voice on or /voice in first.", cfg, voice)
            return "handled"
        heard = voice.listen()
        if not heard:
            say("Didn't catch that - try once more.", cfg, voice)
            return "handled"
        print(dim("  heard: " + heard))
        try:
            reply = brain.respond(heard)
        except Exception as exc:
            say("That instruction broke something: %s" % exc, cfg, voice)
            return "handled"
        say(reply, cfg, voice)
        return "handled"
    if name == "/notes":
        body = read_notes()
        say(body if body else "No notes yet.", cfg, voice)
        return "handled"
    if name == "/config":
        safe = dict(cfg)
        if safe.get("api_key"):
            key = str(safe["api_key"])
            safe["api_key"] = key[:6] + "..." + key[-4:] if len(key) > 12 else "(set)"
        print(dim("  config: %s" % CONFIG_PATH))
        print(dim("  " + json.dumps(safe, indent=2).replace("\n", "\n  ")))
        return "handled"
    if name == "/clear":
        brain.history = []
        brain.ctx = new_context()
        clear_chat_history()
        say("Conversation cleared - I've forgotten our chats.", cfg, voice)
        return "handled"
    if name == "/ask":
        if not arg:
            say("Ask me anything after /ask - like '/ask how do black holes work'.", cfg, voice)
            return "handled"
        ask_cfg = dict(cfg)
        ask_cfg["answer_detail"] = "detailed"
        print(dim("  ~ thinking..."))
        reply = free_brain(arg, ask_cfg, brain.ctx)
        if not reply:
            reply = web_answer(arg) or "I couldn't reach the thinking service - try again in a minute."
        say(reply, cfg, voice)
        return "handled"
    if name == "/detail":
        mode = arg.lower()
        if mode in ("short", "balanced", "detailed"):
            cfg["answer_detail"] = mode
            save_config(cfg)
            labels = {
                "short": "Short answers - one or two sentences.",
                "balanced": "Balanced answers - clear and complete.",
                "detailed": "Detailed answers - full explanations with examples.",
            }
            say(labels[mode], cfg, voice)
        else:
            say("Use /detail short, /detail balanced, or /detail detailed. Currently %s."
                % cfg.get("answer_detail", "balanced"), cfg, voice)
        return "handled"
    if name == "/solve":
        if not arg:
            say("Give me a goal after /solve - like '/solve chrome won't start'.", cfg, voice)
            return "handled"
        if not brain.online():
            say("Deep problem-solving needs an API key in apex_config.json. Offline I can still "
                "diagnose apps, find files and check processes - try 'why won't chrome open', "
                "'find file budget.xlsx' or 'what's using my ram'.", cfg, voice)
            return "handled"
        try:
            say(brain.solve(arg), cfg, voice)
        except Exception as exc:
            say("That attempt hit a wall: %s" % exc, cfg, voice)
        return "handled"
    if name == "/create":
        if not arg:
            say("Give me a brief after /create - like '/create names for a coffee shop'.", cfg, voice)
            return "handled"
        try:
            say(brain.create(arg) if brain.online() else offline_create(arg), cfg, voice)
        except Exception as exc:
            say("That attempt hit a wall: %s" % exc, cfg, voice)
        return "handled"
    if name == "/modes":
        if arg.lower() in ("on", "off"):
            cfg["auto_modes"] = arg.lower() == "on"
            save_config(cfg)
            if cfg["auto_modes"]:
                say("Auto modes on. I'll plan and verify on hard tasks, and brainstorm properly on creative ones.", cfg, voice)
            else:
                say("Auto modes off. Straight answers only.", cfg, voice)
        else:
            say("Use /modes on or /modes off. Currently %s." % ("on" if cfg.get("auto_modes", True) else "off"), cfg, voice)
        return "handled"
    if name == "/brain":
        mode = arg.lower()
        if mode in ("on", "off"):
            cfg["free_brain"] = mode == "on"
            save_config(cfg)
            if cfg["free_brain"]:
                say("Free brain on. I'll use the keyless web model for real questions - "
                    "no API key needed.", cfg, voice)
            else:
                say("Free brain off. I'll stick to instant answers and built-in commands.", cfg, voice)
        else:
            say("Use /brain on or /brain off. The free brain is currently %s."
                % ("on" if cfg.get("free_brain", True) else "off"), cfg, voice)
        return "handled"

    say("I don't know that command. Try /help.", cfg, voice)
    return "handled"


def main():
    parser = argparse.ArgumentParser(description="Apex - personal desktop assistant prototype")
    parser.add_argument("--setup", action="store_true", help="write the config file and exit")
    parser.add_argument("--check", action="store_true", help="run parser self-tests and exit")
    parser.add_argument("--offline", action="store_true", help="force offline mode")
    parser.add_argument("--voice", action="store_true", help="enable text-to-speech for this session")
    args = parser.parse_args()

    try:
        ctypes.windll.kernel32.SetConsoleTitleW("Apex")
    except Exception:
        pass

    enable_vt()
    cfg, created = load_config()

    if args.setup:
        save_config(cfg)
        print("Config written to: %s" % CONFIG_PATH)
        print("Add an api_key (and optionally base_url/model) to unlock full conversation.")
        return 0

    if args.check:
        return run_checks(cfg)

    if args.voice:
        cfg["voice"] = True

    brain = Brain(cfg, force_offline=args.offline)
    voice = Voice(
        output_enabled=bool(cfg.get("voice") or cfg.get("voice_output")),
        input_enabled=bool(cfg.get("voice") or cfg.get("voice_input")),
        rate=int(cfg.get("voice_rate", 0) or 0),
        beeps=bool(cfg.get("voice_beeps", True)),
        voice_name=cfg.get("voice_name", ""),
        engine=cfg.get("voice_engine", "auto"),
        neural_voice=cfg.get("neural_voice", NEURAL_VOICE_DEFAULT),
    )

    print(paint(BANNER, "cyan"))
    print("  hi. im apex.")
    print(dim("  config: %s" % CONFIG_PATH))
    print(dim("  type /help for commands, /quit to exit"))
    if voice.output_enabled:
        print(dim("  speech: %s" % voice.describe_engine()))
        print(dim("  got your voice ready."))
        voice.warm_phrase(AVA_GREETING)
        voice.warm_phrase(AVA_READY)
    print()
    if not voice.input_enabled and voice.stt_available():
        print(dim("  voice ready - /voice on for mic + replies, /wake on to keep listening\n"))

    if created:
        say("Hey. New setup - config file's made. I can answer questions for free, open apps, search, take screenshots, keep notes, do math. Add an API key in %s if you want deeper planning." % CONFIG_PATH.name, cfg, voice)
    elif brain.online():
        name = (cfg.get("user_name") or "").strip()
        say(_maybe_name(cfg, "Hey. What're we doing?"), cfg, voice)
    else:
        say(_maybe_name(cfg, "Ready. Mic on, Ava's voice, free brain. Just talk - no command words."), cfg, voice)

    if not (cfg.get("user_name") or "").strip():
        print(dim("  (tell me your name any time with /name <name>)\n"))

    pending = ""
    hands_free_misses = 0
    mic_hint_shown = False
    wake_mode = bool(cfg.get("wake_mode", True) and voice.input_enabled)

    if wake_mode:
        print(dim("  always-listening. say 'hi ava' to wake me, or 'open ava' to set up fully.\n"))
    elif voice.input_enabled:
        print(dim("  press enter on an empty line to talk, or /wake on for hands-free.\n"))

    while True:
        raw = ""

        if pending:
            raw = pending
            pending = ""
            print(cyan("\nYou    > ") + raw)
        elif wake_mode and voice.input_enabled:
            if _keyboard_waiting():
                try:
                    raw = input(cyan("\nYou    > "))
                except (EOFError, KeyboardInterrupt):
                    print()
                    say("Later.", cfg, voice)
                    return 0
            else:
                if hands_free_misses % 4 == 0:
                    print(dim("  listening..."))
                heard = voice.listen(max_seconds=6.0, quiet=True)
                if not heard:
                    hands_free_misses += 1
                    if hands_free_misses == 3:
                        print(dim("  (still here - speak up, press a key to type, or say 'stop listening')"))
                    time.sleep(0.1 if hands_free_misses < 3 else 0.5)
                    continue
                hands_free_misses = 0
                voice._beep(620, 55)
                print(dim("  heard: " + heard))
                raw = heard.strip()
        else:
            try:
                if voice.input_enabled:
                    prompt = cyan("\nYou  (Enter to talk) ") + cyan("> ")
                else:
                    prompt = cyan("\nYou    ") + cyan("> ")
                raw = input(prompt)
            except (EOFError, KeyboardInterrupt):
                print()
                say("Later.", cfg, voice)
                return 0

        raw = raw.strip()

        # Type "ava" to switch to voice listening for this turn, then return to typing.
        if raw.lower() == "ava" and voice.input_enabled and voice.stt_available():
            print(dim("  listening..."))
            heard = voice.listen()
            if not heard:
                print(dim("  (didn't catch that - try again or type)"))
                continue
            print(dim("  heard: " + heard))
            raw = heard.strip()
            if not raw:
                continue

        if not raw:
            if not voice.input_enabled:
                if not mic_hint_shown:
                    print(dim("  (voice input is off - use /voice on, or type a command)"))
                    mic_hint_shown = True
                continue
            heard = voice.listen()
            if not heard:
                print(dim("  (didn't catch that - try again or type)"))
                continue
            print(dim("  heard: " + heard))
            raw = heard.strip()
            if not raw:
                continue

        if is_ava_wake(raw):
            # Instant wake: set everything up, answer from a pre-synthesized
            # clip, with no model call and no typing delay. "open ava" runs
            # the full self-setup and confirms it is ready.
            status = self_setup(cfg, voice)
            wake_mode = True
            hands_free_misses = 0
            voice._beep(620, 55)
            if is_open_ava_wake(raw):
                print(dim("  setup: " + status))
                spoken = AVA_READY
            else:
                spoken = AVA_GREETING
            print(cyan((cfg.get("assistant_name") or "Apex") + "  ") + spoken)
            voice.say(spoken)
            continue

        lowered = raw.lower()
        if any(phrase in lowered for phrase in ("stop listening", "go to sleep", "hands free off", "hands-free off",
                                                "turn off the mic", "stop the mic")):
            cfg["hands_free"] = False
            cfg["wake_mode"] = False
            save_config(cfg)
            wake_mode = False
            say("Okay - I'll wait. Press Enter to talk, or just type.", cfg, voice)
            continue

        if raw.startswith("/"):
            outcome = handle_slash(raw, cfg, brain, voice)
            if outcome == "quit":
                say("Later. I'll be right here.", cfg, voice)
                return 0
            wake_mode = bool(cfg.get("wake_mode", True) and voice.input_enabled)
            continue

        try:
            intent, _arg = classify(raw)
            if intent == "bye":
                say("Later. I'll be right here.", cfg, voice)
                return 0
            reply = brain.respond(raw)
        except KeyboardInterrupt:
            print()
            say("Stopped that one.", cfg, voice)
            continue
        except Exception as exc:
            say("Something broke on my side: %s" % exc, cfg, voice)
            continue

        say(reply, cfg, voice)
        hands_free_misses = 0

        # Non-wake hands-free: listen for the next instruction without needing Enter.
        if not wake_mode and cfg.get("hands_free") and voice.input_enabled:
            if hands_free_misses >= 2:
                print(dim("  (hands-free resting - press Enter to talk, or type)"))
                hands_free_misses = 0
            else:
                time.sleep(0.1)
                heard = voice.listen()
                if heard:
                    hands_free_misses = 0
                    print(dim("  heard: " + heard))
                    pending = heard.strip()
                else:
                    hands_free_misses += 1


# --------------------------------------------------------------------------
# Self-test (python "Apex ai dev tool.py" --check)
# --------------------------------------------------------------------------


def run_checks(cfg):
    samples = [
        ("hey apex", "greeting"),
        ("how are you doing", "howareyou"),
        ("who are you", "identity"),
        ("what can you do", "help"),
        ("open chrome", "open"),
        ("can you open spotify please", "open"),
        ("launch roblox studio", "open"),
        ("open downloads", "open"),
        ("open youtube", "open"),
        ("crome", "open"),
        ("open crome", "open"),
        ("show me youtube", "open"),
        ("take me to github", "open"),
        ("close chrome", "close"),
        ("shut down spotify", "close"),
        ("search for python decorators", "search"),
        ("google best pizza near me", "search"),
        ("what's the weather", "weather"),
        ("weather in london", "weather"),
        ("what is the capital of france", "answer"),
        ("who is elon musk", "answer"),
        ("how tall is mount everest", "answer"),
        ("tell me about photosynthesis", "answer"),
        ("play lofi hip hop", "youtube"),
        ("search lofi on youtube", "youtube"),
        ("watch lofi beats", "youtube"),
        ("listen to jazz", "youtube"),
        ("put on some music", "youtube"),
        ("take a screenshot", "screenshot"),
        ("grab a screenshot", "screenshot"),
        ("remember that the boss likes dark mode", "note"),
        ("jot down milk", "note"),
        ("remind me to call mom", "note"),
        ("what do you remember", "read_notes"),
        ("lock my computer", "lock"),
        ("system info", "sysinfo"),
        ("copy hello world to clipboard", "clipboard"),
        ("run ipconfig", "command"),
        ("run notepad", "open"),
        ("find file report.docx", "find_file"),
        ("where is the file budget.xlsx", "find_file"),
        ("read file notes.txt", "read_file"),
        ("diagnose spotify", "diagnose"),
        ("why won't chrome open", "diagnose"),
        ("chrome isn't working", "diagnose"),
        ("chrome is broken", "diagnose"),
        ("fix chrome", "diagnose"),
        ("what's using my ram", "processes"),
        ("my pc feels slow", "processes"),
        ("running processes", "processes"),
        ("brainstorm names for a coffee shop", "create"),
        ("come up with ideas for a roblox boss", "create"),
        ("what time is it", "time"),
        ("what's the date", "date"),
        ("are you there", "hearing"),
        ("yes", "confirm"),
        ("no", "deny"),
        ("never mind", "deny"),
        ("thanks", "thanks"),
        ("bye", "bye"),
        ("tell me a joke", "joke"),
        ("what's 2 plus 2", "math"),
        ("convert 10 km to miles", "math"),
        ("100f to c", "math"),
        ("how many ounces in a pound", "math"),
        ("define serendipity", "define"),
        ("why is the sky blue", "explain"),
        ("how does a car engine work", "explain"),
        ("call me alex", "set_name"),
        ("what's my name", "get_name"),
        ("i live in london", "set_city"),
        ("where do i live", "get_city"),
        ("do you like music", "chat"),
        ("whts the weather", "weather"),
        ("opne chrome", "open"),
        ("I need chrome", "open"),
        ("get rid of chrome", "close"),
        ("some lofi beats", "youtube"),
        ("grab a pic of the screen", "screenshot"),
        ("find me info on quantum computing", "search"),
        ("how much memory do i have", "sysinfo"),
        ("chrome keeps crashing", "diagnose"),
        ("I need help", "help"),
        ("what's the difference between cats and dogs", "explain"),
        ("compare python and javascript", "explain"),
        ("remind me about the meeting", "note"),
        ("wat time is it", "time"),
        ("where can i find my report.docx", "find_file"),
        ("chrome search cats", "app_task"),
        ("notepad type hello world", "app_task"),
        ("search for cats in chrome", "app_task"),
        ("spotify play metallica", "app_task"),
        ("open chrome and search cats", "app_task"),
        ("terminal run ipconfig", "app_task"),
        ("chatgpt ask how do black holes work", "app_task"),
        ("ask chatgpt how do black holes work", "app_task"),
        ("asdfghjkl", "unknown"),
    ]

    failures = 0
    print("Parser self-test")
    for text, expected in samples:
        intent, _arg = classify(text)
        ok = intent == expected
        failures += 0 if ok else 1
        print("  %s  %-38s -> %-10s %s" % ("PASS" if ok else "FAIL", text, intent, "" if ok else "(expected %s)" % expected))

    print()
    print("Natural-language self-test")
    natural_samples = [
        ("I need chrome", "open", "chrome"),
        ("let's use github", "open", "github"),
        ("get rid of spotify", "close", "spotify"),
        ("I want to hear some jazz", "youtube", "some jazz"),
        ("find me info on mars", "search", "mars"),
        ("keep that in mind to call mom", "note", "to call mom"),
        ("put that on my clipboard", "clipboard_last", ""),
        ("do an ipconfig", "command", "ipconfig"),
    ]
    for text, expected_intent, expected_arg in natural_samples:
        got_intent, got_arg = classify(text)
        ok = got_intent == expected_intent and (
            not expected_arg or normalize_key(got_arg) == normalize_key(expected_arg))
        failures += 0 if ok else 1
        print("  %s  no-keyword %-36s -> %-9s %s"
              % ("PASS" if ok else "FAIL", text, got_intent,
                 "" if ok else "(expected %s %s)" % (expected_intent, expected_arg)))

    fuzzy_samples = [
        ("crome", APPS, "chrome"),
        ("gogle", SITES, "google"),
        ("downlods", FOLDERS, "downloads"),
    ]
    for name, table, expected in fuzzy_samples:
        got = _fuzzy_key(name, table)
        ok = got == expected
        failures += 0 if ok else 1
        print("  %s  fuzzy %-12s -> %-12s %s" % ("PASS" if ok else "FAIL", name, str(got), "" if ok else "(expected %s)" % expected))

    close_key = _closeable("crome")
    ok = close_key == "chrome"
    failures += 0 if ok else 1
    print("  %s  close target resolves crome -> chrome" % ("PASS" if ok else "FAIL"))

    compound_ok = (
        len(split_compound("open chrome and notepad")) == 2
        and len(split_compound("search for rock and roll")) == 1
        and len(split_compound("open chrome and search for rock and roll")) == 2
    )
    failures += 0 if compound_ok else 1
    print("  %s  compound splitting keeps 'rock and roll' together" % ("PASS" if compound_ok else "FAIL"))

    probe_voice = Voice(False, False)
    speak_ok = probe_voice._speakable("Done.") == "Done." and \
        "rest is on screen" in probe_voice._speakable("word " * 200) and \
        "gigabytes" in probe_voice._speakable("7.7 GB RAM")
    failures += 0 if speak_ok else 1
    print("  %s  long replies are shortened for speech" % ("PASS" if speak_ok else "FAIL"))

    tts_default_ok = DEFAULT_CONFIG.get("voice_output") is True
    failures += 0 if tts_default_ok else 1
    print("  %s  text-to-speech is on by default" % ("PASS" if tts_default_ok else "FAIL"))

    ready_ok = all(DEFAULT_CONFIG.get(key) for key in (
        "voice", "voice_input", "voice_output", "wake_mode", "hands_free", "free_brain"))
    failures += 0 if ready_ok else 1
    print("  %s  everything is enabled on first launch" % ("PASS" if ready_ok else "FAIL"))

    wake_ok = (is_ava_wake("hi ava") and is_ava_wake("Hey Ava!") and is_ava_wake("ava")
               and is_ava_wake("open ava") and is_ava_wake("launch Apex")
               and is_ava_wake("wake up ava")
               and is_open_ava_wake("open ava") and not is_open_ava_wake("hi ava")
               and not is_ava_wake("i like ava") and not is_ava_wake("hi ava, open chrome")
               and not is_ava_wake("open ava and chrome"))
    cache_probe = Voice(False, False)
    cache_probe._audio_cache["test phrase"] = ("cached-audio", 16000)
    cache_ok = cache_probe._synth_neural("test phrase") == ("cached-audio", 16000)
    wake_ok = wake_ok and cache_ok and Voice(False, False, engine="sapi").warm_phrase("hi") is False
    failures += 0 if wake_ok else 1
    print("  %s  'hi ava' / 'open ava' wake and instant cached speech" % ("PASS" if wake_ok else "FAIL"))

    original_answer = web_answer
    globals()["web_answer"] = lambda question: "Paris is the capital of France."
    answer_ok = False
    try:
        answer_ctx = new_context()
        answer_reply = offline_respond("what is the capital of france", cfg, answer_ctx)
        answer_ok = "Paris" in answer_reply
    finally:
        globals()["web_answer"] = original_answer
    failures += 0 if answer_ok else 1
    print("  %s  factual questions use instant answers" % ("PASS" if answer_ok else "FAIL"))

    original_weather = weather_answer
    globals()["weather_answer"] = lambda place, units="f": "Right now it's clear, 70 degrees Fahrenheit."
    weather_ok = False
    try:
        weather_reply = offline_respond("what's the weather in boston", cfg, new_context())
        weather_ok = "70 degrees" in weather_reply
    finally:
        globals()["weather_answer"] = original_weather
    failures += 0 if weather_ok else 1
    print("  %s  weather is answered out loud" % ("PASS" if weather_ok else "FAIL"))

    print()
    print("Smart answers self-test")
    math_ok = (
        "4" in str(math_answer("2+2"))
        and "12" in str(math_answer("15 percent of 80"))
        and "6.2" in str(math_answer("10 km to miles"))
        and "37" in str(math_answer("100f to c"))
        and "16" in str(math_answer("how many ounces in a pound"))
    )
    failures += 0 if math_ok else 1
    print("  %s  math and conversions work offline" % ("PASS" if math_ok else "FAIL"))

    test_cfg = dict(cfg)
    test_cfg["free_brain"] = True
    original_save, original_free, original_dict = save_config, free_brain, dictionary_answer
    original_deep = deep_parse
    original_remember = remember_correction
    defined, asked = [], []
    globals()["save_config"] = lambda c: True
    globals()["remember_correction"] = lambda previous, corrected: False
    globals()["dictionary_answer"] = lambda word: defined.append(word) or \
        "Serendipity (noun): a gift for spotting meaning."
    globals()["free_brain"] = lambda question, c, ctx=None: asked.append(question) or \
        "Because blue light scatters more."
    globals()["deep_parse"] = lambda text, c, ctx=None: {
        "intent": "chat", "arg": text, "answer": "A deeply understood answer."
    }
    brain_ok = deep_ok = False
    try:
        smart_ctx = new_context()
        define_reply = offline_respond("define serendipity", test_cfg, smart_ctx)
        explain_reply = offline_respond("why is the sky blue", test_cfg, smart_ctx)
        more_reply = offline_respond("tell me more", test_cfg, smart_ctx)
        offline_respond("call me Alex", test_cfg, smart_ctx)
        name_reply = offline_respond("what's my name", test_cfg, smart_ctx)
        offline_respond("i live in London", test_cfg, smart_ctx)
        city_reply = offline_respond("where do i live", test_cfg, smart_ctx)
        offline_respond("actually define hello", test_cfg, smart_ctx)

        deep_ctx = new_context()
        deep_reply = offline_respond("so what's the real story with all this", test_cfg, deep_ctx)
        deep_ok = deep_reply == "A deeply understood answer."
        close_ctx = new_context()
        globals()["deep_parse"] = lambda text, c, ctx=None: {
            "intent": "close", "arg": "chrome", "answer": ""
        }
        offline_respond("that thing is driving me nuts, get it off my screen", test_cfg, close_ctx)
        deep_ok = deep_ok and bool(close_ctx.get("pending")) and \
            close_ctx["pending"].get("arg") == "chrome"

        probe_brain = Brain(test_cfg, force_offline=True)
        probe_voice = Voice(False, False)
        handle_slash("/brain off", test_cfg, probe_brain, probe_voice)
        brain_ok = test_cfg.get("free_brain") is False
        handle_slash("/brain on", test_cfg, probe_brain, probe_voice)
    finally:
        globals()["save_config"] = original_save
        globals()["free_brain"] = original_free
        globals()["dictionary_answer"] = original_dict
        globals()["deep_parse"] = original_deep
        globals()["remember_correction"] = original_remember

    smart_ok = (
        "Serendipity" in define_reply
        and "blue light" in explain_reply
        and "blue light" in more_reply
        and "Alex" in name_reply
        and "London" in city_reply
        and defined == ["serendipity", "hello"]
        and any("Tell me more" in question for question in asked)
    )
    failures += 0 if smart_ok else 1
    print("  %s  definitions, explanations, memory and corrections" % ("PASS" if smart_ok else "FAIL"))
    failures += 0 if brain_ok else 1
    print("  %s  /brain toggles the keyless model" % ("PASS" if brain_ok else "FAIL"))
    failures += 0 if deep_ok else 1
    print("  %s  deep understanding resolves implied intent" % ("PASS" if deep_ok else "FAIL"))

    opened, searched, closed = [], [], []
    original_open, original_close, original_search = open_app, close_app, web_search
    globals()["open_app"] = lambda name: (opened.append(name) or (True, "%s is opening." % name))
    globals()["close_app"] = lambda name: (closed.append(name) or (True, "Closed %s." % name))
    globals()["web_search"] = lambda query: (searched.append(query) or (True, "Searching for %s." % query))
    chain_cfg = dict(cfg)
    chain_cfg["app_tasks"] = False  # keep this legacy chain test away from real windows
    ok1 = ok2 = ok3 = ok4 = ok5 = ok6 = ok7 = False
    try:
        ctx = new_context()
        offline_respond("open crome", chain_cfg, ctx)
        ok1 = ctx.get("last_app") == "crome" and opened == ["crome"]
        offline_respond("open it", chain_cfg, ctx)
        ok2 = opened == ["crome", "crome"]
        offline_respond("close chrome", chain_cfg, ctx)
        ok3 = bool(ctx.get("pending"))
        offline_respond("yes", chain_cfg, ctx)
        ok4 = closed == ["chrome"] and not ctx.get("pending")
        offline_respond("do that again", chain_cfg, ctx)
        ok5 = bool(ctx.get("pending"))
        offline_respond("no", chain_cfg, ctx)
        offline_respond("open chrome and search for lofi beats", chain_cfg, ctx)
        ok6 = "chrome" in opened and searched == ["lofi beats"]
        offline_respond("search for rock and roll", chain_cfg, ctx)
        ok7 = searched == ["lofi beats", "rock and roll"]
    finally:
        globals()["open_app"] = original_open
        globals()["close_app"] = original_close
        globals()["web_search"] = original_search

    for label, passed in (
        ("follow-up 'open it' reuses the last app", ok1 and ok2),
        ("voice confirmation before closing an app", ok3 and ok4),
        ("'do that again' replays the last action", ok5),
        ("chained order runs both actions", ok6),
        ("'rock and roll' stays one query", ok7),
    ):
        failures += 0 if passed else 1
        print("  %s  %s" % ("PASS" if passed else "FAIL", label))

    try:
        json.dumps(tool_schemas())
        print("  PASS  tool schemas are JSON-serializable")
    except Exception as exc:
        failures += 1
        print("  FAIL  tool schemas: %s" % exc)

    mode_samples = [
        ("fix chrome so it opens again", "solve"),
        ("figure out why my audio cuts out", "solve"),
        ("brainstorm names for a coffee shop", "create"),
        ("write me a story about a lighthouse", "create"),
        ("open chrome", "chat"),
        ("what's the weather like", "chat"),
    ]
    print()
    print("Mode router self-test")
    for text, expected in mode_samples:
        got = detect_mode(text)
        ok = got == expected
        failures += 0 if ok else 1
        print("  %s  %-42s -> %-7s %s" % ("PASS" if ok else "FAIL", text, got, "" if ok else "(expected %s)" % expected))

    plan = _parse_json_object('```json\n{"steps":[{"step":"open chrome","done_when":"chrome is open"}],"risks":[]}\n```')
    ok = bool(plan and plan.get("steps"))
    failures += 0 if ok else 1
    print("  %s  plan JSON parser handles code fences" % ("PASS" if ok else "FAIL"))

    print()
    print("Brain mode: %s" % ("online" if (cfg.get("api_key") and not False) else "offline"))
    print("Free brain: %s" % ("on" if cfg.get("free_brain", True) else "off"))
    print("Config: %s" % CONFIG_PATH)
    print("Notes: %s" % (notes_preview(3)))
    probe = Voice(
        False, False,
        engine=cfg.get("voice_engine", "auto"),
        neural_voice=cfg.get("neural_voice", NEURAL_VOICE_DEFAULT),
    )
    mic_state = "ready" if probe.stt_available() else "not installed - %s" % VOICE_INSTALL_HINT
    if probe.neural_available():
        tts_state = "%s + Windows SAPI fallback" % probe.describe_engine()
    else:
        try:
            import pyttsx3  # noqa: F401
            tts_state = "Windows SAPI + pyttsx3 (natural voice: %s)" % NEURAL_INSTALL_HINT
        except Exception:
            tts_state = "Windows SAPI (built in) - natural voice: %s" % NEURAL_INSTALL_HINT
    print("Mic input: %s" % mic_state)
    print("Speech output: %s" % tts_state)
    print()
    print("Result: %d failure(s)" % failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())

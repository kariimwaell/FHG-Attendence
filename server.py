#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Fitness House gym attendance server.

- Receives punches pushed by the ZKTeco terminal (ADMS / PUSH protocol)
  at /iclock/... and appends them to attendance.csv.
- Hassan (pin 2) and Jana (pin 7) left the gym and were removed
  completely at Karim's request: on startup their rows are purged
  from attendance.csv, users.csv, state.json and raw.log, and any
  future pin-2/pin-7 punch or user record from the terminal is
  ignored and never stored.
- If attendance-import.csv sits next to server.py at startup (e.g. an
  attendance.csv copied from another PC and renamed), its rows are
  merged into attendance.csv with dedupe by (pin, datetime, status),
  removed pins are skipped, and the import file is renamed to
  attendance-import-merged.csv so it is not merged twice.
- Serves the approved Arabic dashboard (dashboard.html) at / fed live
  from attendance.csv + users.csv.
- Manual punches, rest days, holidays and settings are saved on this
  laptop in state.json via /api/state, so they survive restarts and
  show from any device that opens the page.

Run:  py server.py        (or double-click run.bat)
Dashboard: http://<this-pc-ip>:8082/
Device Cloud Server Settings -> this PC's IP, port 8082, ADMS mode.
"""
import base64
import hashlib
import hmac
import secrets
import csv
import io
import json
import os
import re
import shutil
import sys
import threading
import time
import zipfile
from datetime import datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs
import urllib.error
import urllib.request

BASE = os.path.dirname(os.path.abspath(__file__))
ATT_CSV = os.path.join(BASE, "attendance.csv")
IMPORT_CSV = os.path.join(BASE, "attendance-import.csv")
IMPORT_MERGED_CSV = os.path.join(BASE, "attendance-import-merged.csv")
RAW_LOG = os.path.join(BASE, "raw.log")
USERS_CSV = os.path.join(BASE, "users.csv")
STATE_JSON = os.path.join(BASE, "state.json")
BACKUPS_DIR = os.path.join(BASE, "backups")
PHOTOS_DIR = os.path.join(BASE, "photos")
DASHBOARD_HTML = os.path.join(BASE, "dashboard.html")
PORT = int(os.environ.get("FHG_PORT", "8082"))

# ---------------------------------------------------------- auto-update
# Code-only updates from the public GitHub repo. The updater downloads
# version.json, and when it names a newer version it downloads ONLY
# server.py + dashboard.html, verifies size + sha256 + static syntax/
# version checks ONLY (downloaded code is never executed, 1.2.15),
# backs the old code up in code-backups/, replaces the
# two code files and restarts itself. It never touches attendance.csv,
# state.json, users.csv, photos/ or backups/.
APP_VERSION = "1.2.94"
# Karim (2026-12-31): pause both websites temporarily so the links
# look dead (404), while the fingerprint terminal keeps sending
# punches to /iclock and data keeps being recorded. Resume by
# shipping an update with this False.
SITES_PAUSED = False
UPDATE_BASE_URL = os.environ.get(
    "FHG_UPDATE_BASE_URL",
    "https://raw.githubusercontent.com/kariimwaell/fhg-attendence/main/")
if not UPDATE_BASE_URL.endswith("/"):
    UPDATE_BASE_URL += "/"
try:
    UPDATE_INTERVAL_SEC = max(5, int(os.environ.get(
        "FHG_UPDATE_INTERVAL_SEC", "10")))
except ValueError:
    UPDATE_INTERVAL_SEC = 10
UPDATE_DISABLED = os.environ.get("FHG_UPDATE_DISABLE") == "1"
CODE_BACKUPS_DIR = os.path.join(BASE, "code-backups")
UPDATE_FILES = ("server.py", "dashboard.html")  # whitelist, code only
UPDATE_INFO = {"version": APP_VERSION, "lastCheck": None,
               "status": "idle", "availableVersion": None, "error": None,
               "failures": 0, "nextCheckInSec": UPDATE_INTERVAL_SEC}
_UPDATE_FAILURES = [0]
UPDATE_MAX_BACKOFF_SEC = 3600


def _update_delay():
    """Exponential backoff after failed/bad update checks, capped;
    a successful check resets to the fast interval (fix 30)."""
    if _UPDATE_FAILURES[0] <= 0:
        return UPDATE_INTERVAL_SEC
    return min(UPDATE_MAX_BACKOFF_SEC,
               UPDATE_INTERVAL_SEC * (2 ** _UPDATE_FAILURES[0]))


def _record_update_result(ok):
    _UPDATE_FAILURES[0] = 0 if ok else _UPDATE_FAILURES[0] + 1
    UPDATE_INFO["failures"] = _UPDATE_FAILURES[0]
    UPDATE_INFO["nextCheckInSec"] = _update_delay()
    return UPDATE_INFO["nextCheckInSec"]
UPDATE_LOCK = threading.Lock()
_UPDATE_LAST_LOGGED = [None]

# Employees removed for good (left the gym). Their punches are purged
# from local files on startup and future terminal records for these
# pins/names are ignored, so they never reappear in the dashboard.
REMOVED_PINS = {"2", "7"}   # Hassan, Jana
REMOVED_NAMES = {"hassan", "jana", "حسن", "جنى", "جنا"}


def normalize_pin(pin):
    """Canonical pin: '02', ' 7 ', '7.0', '007.00' -> '2'/'7'."""
    t = str(pin if pin is not None else "").strip()
    m = re.fullmatch(r"(\d+)(?:\.0+)?", t)
    if m:
        return str(int(m.group(1)))
    return t


def normalize_name(name):
    """Name for removed-employee matching: case/space/punctuation-free,
    so ' Hassan. ', 'HAS SAN' and 'Jana-' all match."""
    return re.sub(r"[^0-9a-z\u0600-\u06ff]+", "",
                  str(name if name is not None else "").strip().lower())


def is_removed(pin="", name=""):
    return (normalize_pin(pin) in REMOVED_PINS
            or normalize_name(name) in REMOVED_NAMES)


# One re-entrant lock around every read-modify-write (state, password,
# photo, backup, attendance, users) so concurrent requests cannot
# interleave and lose each other's changes (fix 31).
LOCK = threading.RLock()

# Request-body limits per endpoint (fix 29).
BODY_LIMITS = {"/api/state": 2 * 1024 * 1024,
               "/api/employee/login": 16 * 1024,
               "/api/employee/change-password": 16 * 1024,
               "/api/employee/record": 64 * 1024,
               "/api/employee/record-delete": 16 * 1024,
               "/api/employee/photo": 5 * 1024 * 1024,
               "/api/import-backup": 10 * 1024 * 1024,
               "/api/photo": 5 * 1024 * 1024,
               "/api/password": 16 * 1024}
BODY_LIMIT_DEFAULT = 64 * 1024
BODY_LIMIT_ICLOCK = 5 * 1024 * 1024

# Password guessing rate limit (fix 29): 5 failures / 5 min per IP
# locks further verify attempts from that IP for 5 minutes (429).
PW_MAX_FAILURES = 5
PW_WINDOW_SEC = 300
PW_LOCK_SEC = 300
_PW_FAILURES = {}   # account+ip -> [attempt timestamps]
_PW_LOCKED_UNTIL = {}  # account+ip -> epoch
_PW_LOCK = threading.Lock()  # atomic attempt reservation (1.2.15)

RAW_LOG_MAX_BYTES = int(os.environ.get(
    "FHG_RAW_LOG_MAX_BYTES", str(5 * 1024 * 1024)))  # fix 34
SESSION_COOKIE = "fhg_session"
EMP_SESSION_COOKIE = "fhg_emp_session"
SESSION_TTL_SEC = 7 * 24 * 3600


class StateConflict(ValueError):
    """Incoming stateVersion is older than the saved one (409)."""
    def __init__(self, current):
        super().__init__("state version conflict")
        self.current = current


def parse_dt_flexible(value):
    """Parse 'YYYY-MM-DD HH:MM[:SS]' accepting a 'T' separator, extra
    spaces and a trailing Z. Returns a datetime or None (fix 25)."""
    t = re.sub(r"\s+", " ", str(value or "").strip().replace("T", " ")
               .replace("t", " ")).strip()
    if t.endswith(("Z", "z")):
        t = t[:-1].strip()
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            dt = datetime.strptime(t, fmt)
        except ValueError:
            continue
        if 2000 <= dt.year <= 2100:
            return dt
        return None
    return None


def normalize_dt(value):
    dt = parse_dt_flexible(value)
    return dt.strftime("%Y-%m-%d %H:%M:%S") if dt else None


def normalize_status(value):
    t = str(value if value is not None else "").strip().lower()
    if re.fullmatch(r"\d+", t):
        return str(int(t))
    return t


def punch_key(pin, when, status):
    return f"{normalize_pin(pin)}|{normalize_dt(when) or str(when).strip()}|{normalize_status(status)}"
LAST_DEVICE_SEEN = None

DEFAULT_STATE = {
    "manual": [],          # [{id, name, dt (ISO), note}]
    "rest": {"Malak.Ehab": [4], "Mohamed (TL)": [3]},
                           # {name: [weekdays 0=Sunday..6]} effective in
                           # the current month (compat mirror of
                           # restHistory). Malak Thursday only;
                           # Wednesday is a normal day (Karim,
                           # 2026-12-30).
    "restHistory": {},     # {name: [{from:"YYYY-MM", days:[...]}]}
                           # Weekly-rest schedule by effective month
                           # (1.2.39): editing rest days applies from
                           # NEXT month, never retroactively to the
                           # current/past month (Karim, 2026-12-31).
    "holidays": [],        # [{date (ISO), name}]
    "grace": 10,
    "dupIgnore": True,
    "dupMinutes": 5,
    "backup": True,
    "backupFreq": "يوميًا",
    "homeAccess": False,
    "moneyRate": "50",
    "moneyMult": "1.5",
    "salaries": {},        # {employee name: monthly salary string}; absent/0 = not set
    "moneyNotes": [],      # [{id, name, type: advance|deduction|bonus|water,
                           #   amount (positive string), note, date}]
                           # سلفة/خصم ينقصوا الصافي، إضافي يزوده،
                           # والبند بيتحسب في شهر تاريخه
    "leaves": [{"id": "malak-permission-2026-12-19", "name": "Malak.Ehab",
                "date": "2026-12-19", "note": "إذن امتحان"}],
                           # [{id, name, date (YYYY-MM-DD), note}] approved leave
    "dayStatuses": [],     # [{id, name, date, status}] manager-set day
                           # status (1.2.23): rest|absent|exam|medical|
                           # death — راحة/غياب/غياب امتحان/غياب مرضي/
                           # غياب حالة وفاة. Official = exam/medical/
                           # death (deducts monthly balance).
    "renames": {},         # {pin: display name} تعديل اسم الموظف من المدير
    "profiles": {},        # {employee name: {phone, notes,
                           #   vacationMonthlyAllowance (default 4/month,
                           #   resets monthly, never carried over)}}
    "overrides": [],       # [{key, pin, origDt, status, newDt, deleted, note}]
                           # edits/deletes of device punches, keyed by
                           # pin+original datetime+status so a device
                           # re-send never resurrects/overwrites them
    "notifyEnabled": False,
    "notifySound": True,
    "selfRecords": [],     # [{id,name,type:leave|permission|deduction_day|
                           #   deduction|overtime|bonus|advance,amount,
                           #   date,note,createdAt}] تسجيلات الموظف الذاتية
    "notifications": [],   # [{id,to,name,kind,text,at,read}]
                           # to: "manager" or employee name
    "employeePasswords": {}, # {name:{salt,hash,mustChange}} secret, never sent
    "employeeSecret": None,  # HMAC key for employee sessions; never sent
    "password": None,      # {salt, hash} pbkdf2 record, never plaintext,
                           # never sent to the dashboard (see api_data)
    "stateVersion": 0,     # bumped on every state write (fix 16/17)
    "sessionSecret": None, # HMAC key for session cookies; never sent
                           # to the dashboard or into backups (fix 35)
    "revokedSessions": [], # hashes of logged-out manager sessions
    "revokedEmployeeSessions": [], # hashes of logged-out employee sessions
    "systemNotificationRead": {}, # {employee: [system notification ids]}
    "mohamedTLRename": False, # one-time 1.2.38 migration marker:
                           # Mohamed -> Mohamed (TL) everywhere the
                           # old saved name appears (Karim, 2026-12-30)
    "malakThursdayOnly": False, # one-time 1.2.36 migration marker:
                           # old saved Wed+Thu becomes Thursday only,
                           # then manager edits stay editable
    "mohamedThursdayFromJan": False,
                           # one-time 1.2.39 migration marker: Karim
                           # changed Mohamed (TL) to Thursday live on
                           # 2026-12-31; December stays Wednesday and
                           # Thursday starts 2027-01, preserving his
                           # edit instead of reverting it.
    "mohamedWednesdayNormal": False,
                           # superseded 1.2.42 marker (kept so old
                           # backups still import cleanly)
    "mohamedDecWedNormalWorked": False,
                           # one-time 1.2.43 migration marker: Karim
                           # corrected (2026-12-31) Mohamed (TL)'s
                           # weekly rest is Thursday; December 2026
                           # Wednesdays were his rest but a worked
                           # Wednesday counts as a normal day in
                           # salary, not rest-day overtime, and
                           # December Thursdays are normal days.
}


def log_raw(text):
    try:
        with LOCK:
            # Rotation by size, keep raw.log.1 and raw.log.2 (fix 34).
            try:
                if os.path.getsize(RAW_LOG) > RAW_LOG_MAX_BYTES:
                    for i in (2, 1):
                        src = f"{RAW_LOG}.{i - 1}" if i > 1 else RAW_LOG
                        dst = f"{RAW_LOG}.{i}"
                        if os.path.exists(src):
                            os.replace(src, dst)
            except OSError:
                pass
            with open(RAW_LOG, "a", encoding="utf-8") as f:
                f.write(f"[{datetime.now().isoformat(timespec='seconds')}] {text}\n")
    except OSError:
        pass


# ---------------------------------------------------------------- users
def load_users():
    users = {}
    if os.path.exists(USERS_CSV):
        with open(USERS_CSV, newline="", encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                pin = normalize_pin(row.get("pin") or "")
                name = (row.get("name") or "").strip()
                if pin and not is_removed(pin, name):
                    # 1.2.38: Mohamed shows as Mohamed (TL); the
                    # device/users.csv old name never renames back.
                    if name == "Mohamed":
                        name = "Mohamed (TL)"
                    # 1.2.81: كريم سمّى كود 11 باسم Om Ahmed.
                    if pin == "11" or name == "11":
                        name = "Om Ahmed"
                    try:
                        with open(STATE_JSON, encoding="utf-8") as sf:
                            renames = (json.load(sf).get("renames")
                                       or {})
                        if str(renames.get(pin) or "").strip():
                            name = str(renames[pin]).strip()
                    except Exception:
                        pass
                    users[pin] = name or pin
    users.setdefault("hayam", "Hayam")
    return users


def save_user(pin, name):
    pin = normalize_pin(pin)
    name = str(name or "").strip()
    if is_removed(pin, name):
        return
    with LOCK:
        users = load_users()
        if pin and name and users.get(pin) != name:
            users[pin] = name
            with open(USERS_CSV, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f)
                w.writerow(["pin", "name"])
                for p in sorted(users, key=lambda x: (len(x), x)):
                    w.writerow([p, users[p]])


# ------------------------------------------------------------- attendance
def existing_keys():
    keys = set()
    if os.path.exists(ATT_CSV) and os.path.getsize(ATT_CSV) > 0:
        with open(ATT_CSV, newline="", encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                if not isinstance(row, dict) or row.get("pin") is None:
                    continue
                keys.add(punch_key(row.get("pin") or "",
                                   row.get("datetime") or "",
                                   row.get("status") or ""))
    return keys


# 255 = device "undefined" status; old imported punches and their
# overrides carry it, so it must never make a save fail (1.2.16).
ADMS_STATUSES = {"", "0", "1", "2", "3", "4", "5", "255"}


def valid_adms_pin(pin):
    return bool(re.fullmatch(r"\d{1,10}", normalize_pin(pin)))


def valid_adms_dt(dt):
    """Device clock may skew a little; a far-future punch is bogus."""
    return dt is not None and dt <= datetime.now() + timedelta(hours=48)


def save_attendance(lines):
    """Append new ATTLOG punches to attendance.csv. Datetimes are
    normalized (T separator / no seconds / extra spaces accepted),
    punches with an invalid date are never stored, duplicates skip
    by the unified (pin, datetime, status) key, and removed
    employees (pins 2 and 7, any spelling) are ignored (fix 25/26)."""
    with LOCK:
        keys = existing_keys()
        new_rows = []
        for line in lines:
            parts = line.strip().split("\t")
            if len(parts) < 2 or not parts[0].strip():
                continue
            pin = normalize_pin(parts[0])
            if not valid_adms_pin(pin) or is_removed(pin):
                continue
            when_dt = parse_dt_flexible(parts[1])
            if not valid_adms_dt(when_dt):
                continue  # invalid / far-future date: never stored
            when = when_dt.strftime("%Y-%m-%d %H:%M:%S")
            status = normalize_status(parts[2]) if len(parts) > 2 else ""
            if status not in ADMS_STATUSES:
                continue
            verify = parts[3].strip() if len(parts) > 3 else ""
            key = punch_key(pin, when, status)
            if key in keys:
                continue
            keys.add(key)
            new_rows.append([pin, when, status, verify, line.strip()])
        if new_rows:
            # Inbox: each new device punch lands in that employee's
            # notifications (أي حاجة تحصل تتسجل).
            try:
                _users = load_users()
                _state = load_state()
                for _pin, _when, _st, _vf, _raw in new_rows:
                    _nm = _users.get(_pin)
                    if _nm:
                        add_notification(
                            _state, _nm, _nm, "punch",
                            f"اتسجلت لك بصمة الساعة {_when[11:16]}"
                            f" يوم {_when[:10]}")
                write_state(_state)
            except (ValueError, OSError):
                pass
            # An existing zero-byte file still needs the header, or
            # the first punch would be swallowed as the header row.
            need_header = (not os.path.exists(ATT_CSV)
                           or os.path.getsize(ATT_CSV) == 0)
            with open(ATT_CSV, "a", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f)
                if need_header:
                    w.writerow(["pin", "datetime", "status", "verify", "raw"])
                w.writerows(new_rows)
        return len(new_rows)


def parse_operlog(lines):
    """OPERLOG/USERINFO lines: Name=... runs until the next field, so
    names with spaces are not truncated; identity is the pin."""
    count = 0
    for line in lines:
        if "PIN=" not in line.upper():
            continue
        marks = list(re.finditer(
            r"(?:^|[\t ])([A-Za-z_][A-Za-z0-9_]*)\s*=", line))
        fields = {}
        for i, m in enumerate(marks):
            end = marks[i + 1].start() if i + 1 < len(marks) else len(line)
            fields[m.group(1).lower()] = line[m.end():end].strip(" \t")
        pin = normalize_pin(fields.get("pin", ""))
        name = re.sub(r"\s+", " ", fields.get("name", "")).strip()
        # OPERLOG is unauthenticated device traffic: only a sane pin and
        # a plain display name may create a user, and it may never
        # rename an existing employee (1.2.15). A placeholder name equal
        # to the pin may still be filled in by the real device.
        if (not valid_adms_pin(pin) or not name or len(name) > 60
                or is_removed(pin, name)
                or re.search(r"[<>\"'`\\/;|\x00-\x1f]", name)
                or not re.search(r"[0-9A-Za-z\u0600-\u06ff]", name)):
            continue
        existing = load_users().get(pin)
        if existing and existing != pin and existing != name:
            continue  # never rename an existing employee via OPERLOG
        save_user(pin, name)
        count += 1
    return count


def load_punches(users):
    punches = []
    seen = set()
    if os.path.exists(ATT_CSV) and os.path.getsize(ATT_CSV) > 0:
        with open(ATT_CSV, newline="", encoding="utf-8-sig") as f:
            for r in csv.DictReader(f):
                if not isinstance(r, dict):
                    continue
                pin = normalize_pin(r.get("pin") or "")
                if not pin or is_removed(pin, users.get(pin, "")):
                    continue
                when = normalize_dt(r.get("datetime") or "")
                if when is None:
                    continue
                status = normalize_status(r.get("status") or "")
                key = punch_key(pin, when, status)
                if key in seen:
                    continue
                seen.add(key)
                punches.append({
                    "id": f"dev-{pin}-{when}-{status}",
                    "key": key,
                    "name": users.get(pin, pin),
                    "pin": pin,
                    "dt": when,
                    "origDt": when,
                    "status": status,
                    "kind": "",
                    "manual": False,
                    "edited": False,
                    "note": "",
                })
    punches.sort(key=lambda p: p["dt"])
    return punches


# ------------------------------------------------------------------ state
def normalize_rest(value):
    """Weekly rest days as sorted unique weekday ints 0=Sunday..6.
    Accepts old single-int format (-1/None = none) and new list format."""
    if isinstance(value, (list, tuple, set)):
        days = []
        for v in value:
            try:
                d = int(v)
            except (TypeError, ValueError):
                continue
            if 0 <= d <= 6 and d not in days:
                days.append(d)
        return sorted(days)
    try:
        d = int(value)
    except (TypeError, ValueError):
        return []
    return [d] if 0 <= d <= 6 else []


def clean_rest_map(raw):
    if not isinstance(raw, dict):
        return {}
    return {str(k): normalize_rest(v) for k, v in raw.items()
            if not is_removed(name=k)}


def enforce_malak_rest(rest):
    """Weekly rest days are manager-editable for everyone (1.2.27).
    Defaults (Malak Thursday only, Mohamed (TL) Wed) apply only when no
    saved setting exists; an explicit saved list — even empty —
    wins. The one-time 1.2.36 migration in _normalize_state moves
    Malak's old saved Wed+Thu setting to Thursday only."""
    rest = clean_rest_map(rest)
    rest.setdefault("Malak.Ehab", [4])
    rest.setdefault("Mohamed (TL)", [3])
    return rest


def _month_key(year, month):
    return f"{int(year):04d}-{int(month):02d}"


def _next_month_key(now=None):
    now = now or datetime.now()
    return (_month_key(now.year + 1, 1) if now.month == 12
            else _month_key(now.year, now.month + 1))


def clean_rest_history(raw):
    """{name: [{from:"YYYY-MM", days:[0..6]}]} sorted, one entry
    per effective month; malformed entries dropped."""
    if not isinstance(raw, dict):
        return {}
    out = {}
    for name, entries in raw.items():
        name = str(name or "").strip()
        if not name or is_removed(name=name) or not isinstance(entries, list):
            continue
        by_from = {}
        for e in entries:
            if not isinstance(e, dict):
                continue
            frm = str(e.get("from") or "")
            if not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", frm):
                continue
            by_from[frm] = {"from": frm,
                            "days": normalize_rest(e.get("days"))}
        if by_from:
            out[name] = [by_from[k] for k in sorted(by_from)]
    return out


def rest_days_for_month(history, name, year, month, fallback=None):
    """Rest weekdays effective in one month: latest entry whose
    effective month is <= that month; before the first entry, the
    first entry stands (schedule predates our records)."""
    entries = (history or {}).get(name) or []
    if not entries:
        return list(fallback or [])
    key = _month_key(year, month)
    chosen = entries[0]["days"]
    for e in entries:
        if e["from"] <= key:
            chosen = e["days"]
        else:
            break
    return list(chosen)


def _sync_rest_current(state, now=None):
    """state["rest"] mirrors the schedule effective this month, so
    older readers keep seeing the current month's rest days."""
    now = now or datetime.now()
    history = state.get("restHistory") or {}
    rest = {}
    for name in set(history) | set(state.get("rest") or {}):
        rest[name] = rest_days_for_month(
            history, name, now.year, now.month,
            (state.get("rest") or {}).get(name, []))
    state["rest"] = enforce_malak_rest(rest)
    return state


MALAK_PERMISSION = {"id": "malak-permission-2026-12-19",
                    "name": "Malak.Ehab", "date": "2026-12-19",
                    "note": "إذن امتحان"}


def ensure_malak_permission(leaves):
    """Malak had إذن امتحان on Sat 2026-12-19: not an absence.
    Exactly one entry with that permission's own id is merged in;
    any other leave (even same name+date, different id) is the
    user's own record and is kept untouched (fix 14)."""
    out = []
    for x in leaves if isinstance(leaves, list) else []:
        if not isinstance(x, dict) or is_removed(name=x.get("name", "")):
            continue
        if str(x.get("id") or "") == MALAK_PERMISSION["id"]:
            continue  # replaced by the canonical entry below
        out.append(x)
    out.append(dict(MALAK_PERMISSION))
    return out


_CORRUPT_QUARANTINED = set()


def _quarantine_corrupt_state():
    """If state.json exists but is not valid JSON / not an object,
    copy it to state.json.corrupt-<stamp> before anything overwrites
    it, once per distinct corrupt content (fix 28)."""
    try:
        with open(STATE_JSON, "rb") as f:
            raw = f.read()
    except OSError:
        return None
    if not raw.strip():
        return None
    try:
        if isinstance(json.loads(raw.decode("utf-8")), dict):
            return None
    except (ValueError, UnicodeDecodeError):
        pass
    key = hashlib.sha256(raw).hexdigest()
    if key in _CORRUPT_QUARANTINED:
        return None
    _CORRUPT_QUARANTINED.add(key)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    dest = f"{STATE_JSON}.corrupt-{stamp}"
    n = 1
    while os.path.exists(dest):
        n += 1
        dest = f"{STATE_JSON}.corrupt-{stamp}-{n}"
    try:
        with open(dest, "wb") as f:
            f.write(raw)
        print(f"Corrupt state.json preserved as {os.path.basename(dest)}",
              flush=True)
        return dest
    except OSError:
        return None


def _clean_money(value, default, allow_zero):
    """Validate a money field; returns canonical string or None.
    Arabic-Indic digits (٥٠٠٠), thousands commas (5,000) and the Arabic
    decimal separator are understood; anything else is rejected."""
    if isinstance(value, bool) or value is None:
        return None
    if isinstance(value, (int, float)):
        text = str(value)
    else:
        text = str(value).strip()
        text = text.translate(str.maketrans(
            "٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789"))
        text = text.replace("٬", "").replace(",", "").replace(" ", "")
        text = text.replace("٫", ".")
        if not re.fullmatch(r"\d+(\.\d+)?", text):
            return None
    try:
        num = float(text)
    except (TypeError, ValueError):
        return None
    if num != num or num in (float("inf"), float("-inf")):
        return None
    if num < 0 or (num == 0 and not allow_zero):
        return None
    if num == 0:
        return "0"  # explicit zero stays zero, never back to 50
    text = ("%.4f" % num).rstrip("0").rstrip(".")
    return text


def _clean_salaries(value):
    """{name: salary} with only positive salaries kept.

    Empty/zero means "not set yet" and is dropped; negative or
    non-numeric values return None so the caller can reject them.
    """
    if not isinstance(value, dict):
        return None
    out = {}
    for name, raw in value.items():
        name = str(name or "").strip()
        if not name or is_removed(name=name):
            continue
        if raw is None or (isinstance(raw, str) and not raw.strip()):
            continue
        cleaned = _clean_money(raw, None, True)
        if cleaned is None:
            return None
        if cleaned != "0":
            out[name] = cleaned
    return out


MONEY_NOTE_TYPES = ("advance", "deduction", "bonus", "water")


def _clean_money_notes(value, strict=False):
    """Money notes: [{id, name, type, amount>0, note, date}].

    strict=True (dashboard save): any invalid entry (negative/zero/
    empty amount, bad type/date, missing name) returns None so the
    caller rejects the save with 400. strict=False (state on disk):
    invalid entries are dropped, valid ones kept.
    """
    if not isinstance(value, list):
        return None if strict else []
    out, seen = [], {}
    for i, x in enumerate(value):
        if not isinstance(x, dict):
            if strict:
                return None
            continue
        name = str(x.get("name") or "").strip()
        kind = str(x.get("type") or "").strip().lower()
        amount = _clean_money(x.get("amount"), None, False)
        date = _valid_date(x.get("date"))
        if not name or kind not in MONEY_NOTE_TYPES or amount is None \
                or not date:
            if strict:
                return None
            continue
        if is_removed(name=name):
            continue
        note_id = str(x.get("id") or f"money-note-{i}").strip()[:80] \
            or f"money-note-{i}"
        entry = {"id": note_id, "name": name, "type": kind,
                 "amount": amount, "note": str(x.get("note") or "")[:200],
                 "date": date,
                 "source": "employee" if x.get("source") == "employee"
                           else "manager"}
        if note_id in seen:
            out[seen[note_id]] = entry
        else:
            seen[note_id] = len(out)
            out.append(entry)
    return out


def _clamp_int(value, default, lo, hi):
    try:
        if isinstance(value, bool):
            raise ValueError
        return max(lo, min(hi, int(float(value))))
    except (TypeError, ValueError):
        return default


def _valid_date(value):
    t = str(value or "").strip()[:10]
    try:
        datetime.strptime(t, "%Y-%m-%d")
        return t
    except ValueError:
        return None


DAY_STATUS_LABELS = {"rest": "راحة", "absent": "غياب",
                     "exam": "غياب امتحان", "medical": "غياب مرضي",
                     "death": "غياب حالة وفاة"}


def _clean_day_statuses(value, strict=False):
    """Manager day statuses: one per employee+date, last wins."""
    if not isinstance(value, list):
        return None if strict else []
    out, seen = [], {}
    for i, x in enumerate(value):
        if not isinstance(x, dict):
            if strict:
                return None
            continue
        name = str(x.get("name") or "").strip()
        status = str(x.get("status") or "").strip().lower()
        date = _valid_date(x.get("date"))
        if not name or status not in DAY_STATUS_LABELS or not date:
            if strict:
                return None
            continue
        if is_removed(name=name):
            continue
        entry = {"id": str(x.get("id") or f"day-status-{i}")[:80],
                 "name": name, "date": date, "status": status}
        key = (name, date)
        if key in seen:
            out[seen[key]] = entry
        else:
            seen[key] = len(out)
            out.append(entry)
    return out


SELF_RECORD_TYPES = ("bonus", "advance", "deduction_day",
                     "deduction_half", "deduction", "water",
                     "leave", "permission", "overtime")
# الأنواع اللي الموظف يقدر يسجلها بنفسه دلوقتي (1.2.52)
EMP_RECORD_TYPES = ("bonus", "advance", "deduction", "water")
SELF_RECORD_LABELS = {"bonus": "مكافأة", "advance": "سلفة",
                      "deduction_day": "خصم يوم",
                      "deduction_half": "خصم نص يوم",
                      "deduction": "خصم", "water": "مايه",
                      "leave": "إجازة", "permission": "إذن",
                      "overtime": "إضافي"}


def _clean_self_records(value, strict=False):
    if not isinstance(value, list):
        return None if strict else []
    out, seen = [], {}
    for i, x in enumerate(value):
        if not isinstance(x, dict):
            if strict:
                return None
            continue
        name = str(x.get("name") or "").strip()
        kind = str(x.get("type") or "").strip().lower()
        date = _valid_date(x.get("date"))
        amount = None
        if kind in ("deduction", "overtime", "bonus", "advance",
                    "deduction_half", "water"):
            amount = _clean_money(x.get("amount"), None, False)
        elif kind == "deduction_day":
            amount = _clean_money(x.get("amount"), None, False) or "1"
        if not name or kind not in SELF_RECORD_TYPES or not date or \
                (kind in ("deduction", "overtime", "bonus", "advance",
                          "deduction_half", "water")
                 and amount is None):
            if strict:
                return None
            continue
        if is_removed(name=name):
            continue
        rid = str(x.get("id") or f"self-{i}").strip()[:80] or f"self-{i}"
        # 1.2.32: employee self-records wait for manager approval.
        # Records from before this version have no status and stay
        # approved exactly as they were.
        status = str(x.get("status") or "approved").strip().lower()
        if status not in ("pending", "approved", "rejected"):
            status = "approved"
        try:
            days = int(x.get("days") or 0)
        except (TypeError, ValueError):
            days = 0
        entry = {"id": rid, "name": name, "type": kind,
                 "amount": amount, "date": date, "status": status,
                 "days": days if 1 <= days <= 4 else None,
                 "note": str(x.get("note") or "")[:200],
                 "clientId": str(x.get("clientId") or "")[:80],
                 "createdAt": str(x.get("createdAt") or "")[:30],
                 "decidedAt": str(x.get("decidedAt") or "")[:30]}
        if rid in seen:
            out[seen[rid]] = entry
        else:
            seen[rid] = len(out)
            out.append(entry)
    return out


def _clean_notifications(value):
    if not isinstance(value, list):
        return []
    out = []
    for i, x in enumerate(value[-1000:]):
        if not isinstance(x, dict) or not str(x.get("text") or "").strip():
            continue
        to = str(x.get("to") or "").strip()
        if not to or (to != "manager" and is_removed(name=to)):
            continue
        out.append({"id": str(x.get("id") or f"ntf-{i}")[:80],
                    "to": to, "name": str(x.get("name") or "")[:80],
                    "kind": str(x.get("kind") or "")[:40],
                    "text": str(x.get("text") or "")[:300],
                    "at": str(x.get("at") or "")[:30],
                    "read": bool(x.get("read"))})
    return out


def _clean_employee_passwords(value):
    if not isinstance(value, dict):
        return {}
    out = {}
    for name, rec in value.items():
        name = str(name or "").strip()
        if not name or is_removed(name=name) or not isinstance(rec, dict):
            continue
        if rec.get("salt") and rec.get("hash"):
            out[name] = {"salt": str(rec["salt"]), "hash": str(rec["hash"]),
                         "mustChange": bool(rec.get("mustChange"))}
    return out


def add_notification(state, to, name, kind, text):
    """Append an inbox notification (manager or one employee)."""
    state.setdefault("notifications", []).append({
        "id": "ntf-" + secrets.token_hex(8), "to": to, "name": name or "",
        "kind": kind, "text": text,
        "at": datetime.now().isoformat(timespec="seconds"),
        "read": False})
    state["notifications"] = state["notifications"][-1000:]


def normalize_phone(value):
    """Egyptian phone canonical form: digits, drop +20/0020/leading 0."""
    digits = re.sub(r"\D", "", str(value or ""))
    if digits.startswith("0020"):
        digits = digits[4:]
    elif digits.startswith("20") and len(digits) > 10:
        digits = digits[2:]
    return digits.lstrip("0")



def _normalize_state(state):
    """Schema validation/coercion for a state dict from disk (fix 28).
    Unknown/wrong-typed fields fall back to defaults; valid data,
    including moneyRate '0', is preserved."""
    if not state.get("mohamedTLRename"):
        # Karim (2026-12-30): Mohamed -> Mohamed (TL). Rename the
        # old saved name once, everywhere it keys data, so attendance
        # and salary stay attached; then the marker stops re-runs.
        _old, _new = "Mohamed", "Mohamed (TL)"
        for _key in ("rest", "restHistory", "salaries", "profiles",
                     "employeePasswords", "systemNotificationRead"):
            _d = state.get(_key)
            if isinstance(_d, dict) and _old in _d:
                _d.setdefault(_new, _d.pop(_old))
                _d.pop(_old, None)
        for _key in ("manual", "leaves", "moneyNotes",
                     "dayStatuses", "selfRecords", "notifications"):
            _lst = state.get(_key)
            if isinstance(_lst, list):
                for _x in _lst:
                    if isinstance(_x, dict):
                        for _f in ("name", "to"):
                            if _x.get(_f) == _old:
                                _x[_f] = _new
        state["mohamedTLRename"] = True
    if not isinstance(state.get("manual"), list):
        state["manual"] = []
    manual = []
    for i, m in enumerate(state["manual"]):
        if not isinstance(m, dict) or not m.get("name"):
            continue
        if is_removed(name=m.get("name", "")):
            continue
        kind = str(m.get("kind") or "").strip().lower()
        manual.append({"id": str(m.get("id") or f"m-{i}"),
                       "name": str(m.get("name") or ""),
                       "dt": str(m.get("dt") or ""),
                       "kind": kind if kind in ("in", "out") else "",
                       "note": str(m.get("note") or "")})
    state["manual"] = manual
    state["rest"] = enforce_malak_rest(state.get("rest"))
    if not state.get("malakThursdayOnly"):
        # Karim (2026-12-30): Malak's weekly leave is Thursday only.
        # Wednesday is an exception/normal day: worked = normal
        # attendance, missed = normal absence. Migrate the old saved
        # Wed+Thu once; later manager edits remain editable.
        state["rest"]["Malak.Ehab"] = [4]
        state["malakThursdayOnly"] = True
    # Weekly-rest schedule by effective month (1.2.39). Build the
    # history from the saved rest map when absent; a saved history
    # (manager edits, incl. pending next-month changes) is kept.
    _history = clean_rest_history(state.get("restHistory"))
    for _name, _days in state["rest"].items():
        _history.setdefault(_name, [{"from": "0000-01", "days": list(_days)}])
    if not state.get("malakThursdayOnly"):
        pass  # marker set above; Malak already Thursday-only
    if not state.get("mohamedThursdayFromJan"):
        # Karim changed Mohamed (TL) to Thursday on the live site
        # (2026-12-31): keep his edit, but December 2026 stays
        # Wednesday (Thursdays worked in December are normal days,
        # not rest-day overtime) and Thursday starts 2027-01.
        _history["Mohamed (TL)"] = [
            {"from": "0000-01", "days": [3]},
            {"from": "2027-01", "days": [4]}]
        state["mohamedThursdayFromJan"] = True
    if not state.get("mohamedDecWedNormalWorked"):
        # Karim (2026-12-31): Mohamed (TL)'s weekly rest is
        # Thursday. December 2026 stays Wednesday-rest /
        # Thursday-normal; a worked December Wednesday is a
        # normal salary day (dashboard/honor logic), not overtime.
        _history["Mohamed (TL)"] = [
            {"from": "0000-01", "days": [3]},
            {"from": "2027-01", "days": [4]}]
        state["mohamedDecWedNormalWorked"] = True
    state["restHistory"] = _history
    _sync_rest_current(state)
    if not isinstance(state.get("holidays"), list):
        state["holidays"] = []
    state["holidays"] = [
        {"date": _valid_date(h.get("date")), "name": str(h.get("name") or "")}
        for h in state["holidays"] if isinstance(h, dict)
        and _valid_date(h.get("date"))]
    state["grace"] = _clamp_int(state.get("grace"), 10, 0, 180)
    state["dupMinutes"] = _clamp_int(state.get("dupMinutes"), 5, 0, 120)
    state["dupIgnore"] = bool(state.get("dupIgnore", True))
    state["backup"] = bool(state.get("backup", True))
    state["backupFreq"] = str(state.get("backupFreq") or "يوميًا")[:40]
    state["homeAccess"] = bool(state.get("homeAccess"))
    state["moneyRate"] = _clean_money(state.get("moneyRate"), "50", True) or "50"
    state["moneyMult"] = _clean_money(state.get("moneyMult"), "1.5", False) or "1.5"
    state["salaries"] = _clean_salaries(state.get("salaries")) or {}
    state["moneyNotes"] = _clean_money_notes(state.get("moneyNotes"))
    if not isinstance(state.get("leaves"), list):
        state["leaves"] = []
    state["leaves"] = ensure_malak_permission([
        {"id": str(x.get("id") or f"leave-{i}"),
         "name": str(x.get("name") or ""),
         "date": _valid_date(x.get("date")),
         "note": str(x.get("note") or "")}
        for i, x in enumerate(state["leaves"])
        if isinstance(x, dict) and x.get("name") and _valid_date(x.get("date"))
        and not is_removed(name=x.get("name", ""))])
    if not isinstance(state.get("profiles"), dict):
        state["profiles"] = {}
    profiles = {}
    for name, prof in state["profiles"].items():
        if is_removed(name=name) or not isinstance(prof, dict):
            continue
        # Monthly allowance only (1.2.15): the old yearly
        # vacationAllowance (21/48) is ignored on purpose so it can
        # never become 21 days per month. Default 4, resets monthly.
        profiles[str(name)] = {
            "phone": str(prof.get("phone") or "")[:40],
            "notes": str(prof.get("notes") or "")[:1000],
            "vacationMonthlyAllowance": _clamp_int(
                prof.get("vacationMonthlyAllowance"), 4, 0, 31),
            # Fixed salary (1.2.35): no overtime/shortage money,
            # advances/notes only. Malak defaults to fixed per
            # Karim; an explicit saved value always wins.
            "fixedSalary": prof.get("fixedSalary")
                if isinstance(prof.get("fixedSalary"), bool)
                else str(name) == "Malak.Ehab",
            # طريقة قبض المرتب (1.2.80): إنستا باي أو محفظة.
            "payMethod": prof.get("payMethod")
                if prof.get("payMethod") in ("instapay", "wallet")
                else "instapay",
            "instapayLink": str(prof.get("instapayLink") or "")[:300]
                if str(prof.get("instapayLink") or "").startswith(
                    "https://ipn.eg/") else "",
            "walletNumber": "".join(
                ch for ch in str(prof.get("walletNumber") or "")
                if ch.isdigit())[:11],
            "coverOnly": prof.get("coverOnly")
                if isinstance(prof.get("coverOnly"), bool)
                else str(name) == "Karim"}
    state["profiles"] = profiles
    if not isinstance(state.get("overrides"), list):
        state["overrides"] = []
    overrides = {}
    for o in state["overrides"]:
        if not isinstance(o, dict):
            continue
        pin = normalize_pin(o.get("pin") or "")
        orig = normalize_dt(o.get("origDt") or "")
        status = normalize_status(o.get("status") or "")
        if not pin or not orig or is_removed(pin):
            continue
        deleted = bool(o.get("deleted"))
        new_dt = normalize_dt(o.get("newDt") or "")
        if not deleted and not new_dt:
            continue
        key = punch_key(pin, orig, status)
        overrides[key] = {"key": key, "pin": pin, "origDt": orig,
                          "status": status,
                          "newDt": None if deleted else new_dt,
                          "deleted": deleted,
                          "note": str(o.get("note") or "")[:200]}
    state["overrides"] = list(overrides.values())
    state["dayStatuses"] = _clean_day_statuses(
        state.get("dayStatuses"))
    state["notifyEnabled"] = bool(state.get("notifyEnabled"))
    state["notifySound"] = bool(state.get("notifySound", True))
    state["selfRecords"] = _clean_self_records(state.get("selfRecords"))
    state["notifications"] = _clean_notifications(state.get("notifications"))
    state["employeePasswords"] = _clean_employee_passwords(
        state.get("employeePasswords"))
    esecret = state.get("employeeSecret")
    state["employeeSecret"] = esecret if (isinstance(esecret, str)
                                          and len(esecret) >= 32) else None
    pw = state.get("password")
    if not (isinstance(pw, dict) and pw.get("salt") and pw.get("hash")):
        state["password"] = None
    for _key in ("revokedSessions", "revokedEmployeeSessions"):
        _v = state.get(_key)
        state[_key] = [str(x)[:80] for x in _v[-500:]] \
            if isinstance(_v, list) else []
    _snr = state.get("systemNotificationRead")
    state["systemNotificationRead"] = {
        str(k): [str(x)[:80] for x in v[-200:]]
        for k, v in _snr.items() if isinstance(v, list)} \
        if isinstance(_snr, dict) else {}
    ver = state.get("stateVersion")
    state["stateVersion"] = ver if (isinstance(ver, int)
                                    and not isinstance(ver, bool)
                                    and ver >= 0) else 0
    secret = state.get("sessionSecret")
    state["sessionSecret"] = secret if (isinstance(secret, str)
                                        and len(secret) >= 32) else None
    return state


def load_state():
    state = {k: (dict(v) if isinstance(v, dict)
                 else list(v) if isinstance(v, list) else v)
             for k, v in DEFAULT_STATE.items()}
    if os.path.exists(STATE_JSON):
        _quarantine_corrupt_state()
        try:
            with open(STATE_JSON, encoding="utf-8") as f:
                saved = json.load(f)
            if isinstance(saved, dict):
                state.update({k: saved[k] for k in DEFAULT_STATE
                              if k in saved})
        except (OSError, ValueError):
            pass
    return _normalize_state(state)


def write_state(state):
    """Atomically write state, bumping stateVersion past whatever is
    currently on disk. Caller holds LOCK (re-entrant)."""
    with LOCK:
        _quarantine_corrupt_state()
        current = 0
        try:
            with open(STATE_JSON, encoding="utf-8") as f:
                on_disk = json.load(f)
            if isinstance(on_disk, dict):
                v = on_disk.get("stateVersion")
                if isinstance(v, int) and not isinstance(v, bool) and v >= 0:
                    current = v
        except (OSError, ValueError):
            pass
        state = _normalize_state(dict(state))
        state["stateVersion"] = current + 1
        tmp = STATE_JSON + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, indent=1)
        os.replace(tmp, STATE_JSON)
    return state


def _clean_profiles_strict(value):
    """Manager-save/import profiles: reject malformed entries and a
    phone shared by two employees (1.2.15). Returns dict or raises."""
    if not isinstance(value, dict):
        raise ValueError("profiles must be an object")
    out, phones = {}, {}
    for name, prof in value.items():
        name = str(name or "").strip()
        if not name or is_removed(name=name):
            continue
        if not isinstance(prof, dict):
            raise ValueError(f"profile of {name} is malformed")
        phone = str(prof.get("phone") or "")[:40]
        norm = normalize_phone(phone)
        if norm:
            if norm in phones and phones[norm] != name:
                raise ValueError(
                    "رقم التليفون ده مسجل لموظف تاني ("
                    + phones[norm] + ") — كل موظف لازم يبقى برقم مختلف")
            phones[norm] = name
        allowance = prof.get("vacationMonthlyAllowance", 4)
        if isinstance(allowance, bool) or allowance is None:
            raise ValueError("vacationMonthlyAllowance must be a number")
        try:
            allowance = int(float(str(allowance).translate(
                str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789"))))
        except (TypeError, ValueError):
            raise ValueError("vacationMonthlyAllowance must be a number")
        fixed = prof.get("fixedSalary")
        out[name] = {"phone": phone,
                     "notes": str(prof.get("notes") or "")[:1000],
                     "vacationMonthlyAllowance":
                         max(0, min(31, allowance)),
                     "fixedSalary": fixed if isinstance(fixed, bool)
                         else name == "Malak.Ehab",
                     "payMethod": prof.get("payMethod")
                         if prof.get("payMethod") in ("instapay", "wallet")
                         else "instapay",
                     "instapayLink": str(prof.get("instapayLink") or "")[:300]
                         if str(prof.get("instapayLink") or "").startswith(
                             "https://ipn.eg/") else "",
                     "walletNumber": "".join(
                         ch for ch in str(prof.get("walletNumber") or "")
                         if ch.isdigit())[:11],
                     "coverOnly": prof.get("coverOnly")
                         if isinstance(prof.get("coverOnly"), bool)
                         else name == "Karim"}
    return out


def _clean_overrides_strict(value):
    """Punch overrides, tolerant of old shapes (1.2.16).

    The dashboard re-sends every override on every save, so one old
    entry the server no longer likes (e.g. status 255 from imported
    punches) used to reject the WHOLE save — money notes included.
    Now: valid old shapes are accepted and normalized (status 255,
    numeric pin/status, 'T' datetimes, key-only entries, deleted as
    1/'true'), truly broken entries are dropped on their own, and
    only an edit into the future is a real rejection, in Arabic."""
    if not isinstance(value, list):
        raise ValueError("قائمة تعديلات البصمات مش صالحة")
    out = {}
    for o in value:
        if not isinstance(o, dict):
            continue
        pin = normalize_pin(o.get("pin") or "")
        orig = parse_dt_flexible(o.get("origDt") or "")
        status = normalize_status(o.get("status") or "")
        if (not pin or orig is None) and o.get("key"):
            bits = str(o["key"]).split("|")
            if len(bits) == 3:
                pin = pin or normalize_pin(bits[0])
                orig = orig or parse_dt_flexible(bits[1])
                status = status or normalize_status(bits[2])
        if not valid_adms_pin(pin) or orig is None \
                or status not in ADMS_STATUSES or is_removed(pin):
            continue
        raw_deleted = o.get("deleted")
        deleted = raw_deleted is True or raw_deleted == 1 or \
            str(raw_deleted).strip().lower() in ("true", "1", "yes")
        new_dt = None
        if not deleted:
            parsed = parse_dt_flexible(o.get("newDt") or "")
            if parsed is None:
                continue
            if parsed > datetime.now() + timedelta(minutes=5):
                raise ValueError(
                    "ما ينفعش تعدّل بصمة لتاريخ في المستقبل")
            new_dt = parsed.strftime("%Y-%m-%d %H:%M:%S")
        orig_s = orig.strftime("%Y-%m-%d %H:%M:%S")
        key = punch_key(pin, orig_s, status)
        out[key] = {"key": key, "pin": pin, "origDt": orig_s,
                    "status": status, "newDt": new_dt,
                    "deleted": deleted,
                    "note": str(o.get("note") or "")[:200]}
    return list(out.values())


def save_state(incoming):
    """Merge a dashboard save into the current state under one lock.

    - Partial saves never wipe keys they did not send (fix 28).
    - 'password'/'sessionSecret' in the payload are ignored entirely;
      the password only changes via /api/password (fix 36).
    - stateVersion is REQUIRED (1.2.15): a manager save without it
      is rejected, and a stale one is a StateConflict (409).
    - Invalid manual dates/kinds, leave/holiday dates and negative
      money values are rejected (400) instead of silently dropped.
    """
    if not isinstance(incoming, dict):
        raise ValueError("state must be an object")
    with LOCK:
        state = load_state()
        _old_notes = {n["id"]: n for n in state.get("moneyNotes", [])}
        _old_leaves = {l["id"]: l for l in state.get("leaves", [])}
        _old_day_statuses = {(d["name"], d["date"]): d.get("status")
                             for d in state.get("dayStatuses", [])}
        _old_manual = {m["id"]: m for m in state.get("manual", [])}
        _old_overrides = {o["key"]: o for o in state.get("overrides", [])}
        _old_salaries = dict(state.get("salaries") or {})
        ver = incoming.get("stateVersion")
        if isinstance(ver, bool) or not isinstance(ver, int):
            raise ValueError("stateVersion is required and must be "
                             "an integer")
        if ver != state["stateVersion"]:
            raise StateConflict(state["stateVersion"])
        if "manual" in incoming:
            if not isinstance(incoming["manual"], list):
                raise ValueError("manual must be a list")
            manual = []
            for i, m in enumerate(incoming["manual"]):
                if not isinstance(m, dict) or not str(m.get("name") or "").strip():
                    raise ValueError("manual entry needs a name")
                if is_removed(name=m.get("name", "")):
                    continue
                raw_dt = str(m.get("dt") or "")
                try:
                    parsed = datetime.fromisoformat(
                        raw_dt.replace("Z", "+00:00"))
                except ValueError:
                    raise ValueError(f"invalid manual date: {raw_dt!r}")
                if parsed.tzinfo is not None:
                    parsed = parsed.astimezone().replace(tzinfo=None)
                if parsed > datetime.now() + timedelta(minutes=5):
                    raise ValueError(
                        "ما ينفعش تضيف بصمة في المستقبل")
                kind = str(m.get("kind") or "").strip().lower()
                if kind not in ("", "in", "out"):
                    raise ValueError("manual kind must be in/out")
                manual.append({"id": str(m.get("id") or f"m-{i}"),
                               "name": str(m.get("name")),
                               "dt": raw_dt, "kind": kind,
                               "note": str(m.get("note") or "")})
            state["manual"] = manual
        if "restHistory" in incoming:
            # New dashboard sends the full effective-month schedule;
            # merge per employee so partial payloads wipe nobody.
            cleaned_history = clean_rest_history(
                incoming.get("restHistory"))
            merged_history = dict(state.get("restHistory") or {})
            merged_history.update(cleaned_history)
            state["restHistory"] = merged_history
            if incoming.get("mohamedThursdayFromJan") is True:
                state["mohamedThursdayFromJan"] = True
            if incoming.get("mohamedWednesdayNormal") is True:
                state["mohamedWednesdayNormal"] = True
            if incoming.get("mohamedDecWedNormalWorked") is True:
                state["mohamedDecWedNormalWorked"] = True
            _sync_rest_current(state)
        elif "rest" in incoming:
            # Old dashboard: a rest-day edit applies from NEXT month
            # only (1.2.39), never retroactively to this month.
            cleaned = clean_rest_map(incoming.get("rest"))
            history = clean_rest_history(state.get("restHistory"))
            nxt = _next_month_key()
            for name, days in cleaned.items():
                entries = [e for e in history.get(name, [])
                           if e["from"] != nxt]
                entries.append({"from": nxt, "days": list(days)})
                history[name] = sorted(entries, key=lambda e: e["from"])
            state["restHistory"] = history
            _sync_rest_current(state)
        if "holidays" in incoming:
            if not isinstance(incoming["holidays"], list):
                raise ValueError("holidays must be a list")
            holidays = []
            for h in incoming["holidays"]:
                if not isinstance(h, dict) or not _valid_date(h.get("date")):
                    raise ValueError("invalid holiday date")
                holidays.append({"date": _valid_date(h.get("date")),
                                 "name": str(h.get("name") or "")})
            state["holidays"] = holidays
        if "leaves" in incoming:
            if not isinstance(incoming["leaves"], list):
                raise ValueError("leaves must be a list")
            leaves = []
            for i, x in enumerate(incoming["leaves"]):
                if not isinstance(x, dict) or not str(x.get("name") or "").strip():
                    raise ValueError("leave entry needs a name")
                if is_removed(name=x.get("name", "")):
                    continue
                if not _valid_date(x.get("date")):
                    raise ValueError("invalid leave date")
                leaves.append({"id": str(x.get("id") or f"leave-{i}"),
                               "name": str(x.get("name")),
                               "date": _valid_date(x.get("date")),
                               "note": str(x.get("note") or "")})
            _seen_leave, _deduped = set(), []
            for _l in leaves:
                _k = (_l["name"], _l["date"])
                if _k in _seen_leave and \
                        _l["id"] != MALAK_PERMISSION["id"]:
                    continue
                _seen_leave.add(_k)
                _deduped.append(_l)
            state["leaves"] = _deduped
        if "dayStatuses" in incoming:
            cleaned_statuses = _clean_day_statuses(
                incoming["dayStatuses"], strict=True)
            if cleaned_statuses is None:
                raise ValueError(
                    "day status needs name, valid date and status "
                    "rest/absent/exam/medical/death")
            state["dayStatuses"] = cleaned_statuses
        if "renames" in incoming and isinstance(incoming["renames"], dict):
            state["renames"] = {
                str(k)[:20]: str(v).strip()[:80]
                for k, v in incoming["renames"].items()
                if str(v or "").strip()}
        if "profiles" in incoming:
            cleaned_profiles = _clean_profiles_strict(
                incoming["profiles"])
            # A partial payload must not wipe other employees' phones:
            # merge per employee, then re-check phone uniqueness on
            # the merged result.
            merged_profiles = dict(state.get("profiles") or {})
            merged_profiles.update(cleaned_profiles)
            state["profiles"] = _clean_profiles_strict(merged_profiles)
        if "overrides" in incoming:
            state["overrides"] = _clean_overrides_strict(
                incoming["overrides"])
        for key in ("grace", "dupMinutes"):
            if key in incoming:
                hi = 180 if key == "grace" else 120
                val = _clamp_int(incoming[key], None, 0, hi)
                if val is None:
                    raise ValueError(f"{key} must be a number")
                state[key] = val
        if "moneyRate" in incoming:
            rate = _clean_money(incoming["moneyRate"], None, True)
            if rate is None:
                raise ValueError("moneyRate must be >= 0")
            state["moneyRate"] = rate
        if "moneyMult" in incoming:
            mult = _clean_money(incoming["moneyMult"], None, False)
            if mult is None:
                raise ValueError("moneyMult must be > 0")
            state["moneyMult"] = mult
        if "salaries" in incoming:
            cleaned = _clean_salaries(incoming["salaries"])
            if cleaned is None:
                raise ValueError("salary must be >= 0")
            # Merge per employee: a partial payload never wipes other
            # salaries; an explicit empty/zero removes that employee.
            merged = dict(state.get("salaries") or {})
            for name, raw in incoming["salaries"].items():
                name = str(name or "").strip()
                if not name:
                    continue
                if name in cleaned:
                    merged[name] = cleaned[name]
                else:
                    merged.pop(name, None)
            state["salaries"] = merged
        if "moneyNotes" in incoming:
            cleaned_notes = _clean_money_notes(incoming["moneyNotes"],
                                               strict=True)
            if cleaned_notes is None:
                raise ValueError(
                    "money note needs name, type advance/deduction/bonus/water, "
                    "amount > 0 and a valid date")
            state["moneyNotes"] = cleaned_notes
        for key in ("dupIgnore", "backup", "homeAccess",
                    "notifyEnabled", "notifySound"):
            if key in incoming:
                state[key] = bool(incoming[key])
        if "backupFreq" in incoming:
            state["backupFreq"] = str(incoming["backupFreq"] or "")[:40]
        # password/sessionSecret/stateVersion from the payload are
        # never copied: current values in `state` stand. Employee
        # passwords/secret, self-records and notifications are also
        # server-owned: a manager save can never wipe or forge them.
        # Mirror manager actions into the employee inbox.
        _note_labels = {"advance": "سلفة", "deduction": "خصم",
                        "bonus": "إضافي/مكافأة", "water": "مايه"}
        for n in state.get("moneyNotes", []):
            if n["id"] not in _old_notes and n.get("source") != "employee":
                add_notification(
                    state, n["name"], n["name"], "money-note",
                    f"المدير سجّل عليك {_note_labels.get(n['type'], n['type'])}"
                    f" {n['amount']} جنيه بتاريخ {n['date']}"
                    + (f" — {n['note']}" if n.get("note") else ""))
        for n in state.get("moneyNotes", []):
            _old = _old_notes.get(n["id"])
            if _old and n.get("source") != "employee" and (
                    _old.get("amount") != n.get("amount")
                    or _old.get("date") != n.get("date")
                    or _old.get("type") != n.get("type")):
                add_notification(
                    state, n["name"], n["name"], "money-note-edit",
                    f"المدير عدّل بند "
                    f"{_note_labels.get(n['type'], n['type'])}: بقى "
                    f"{n['amount']} جنيه بتاريخ {n['date']} "
                    f"(كان {_old.get('amount')} جنيه بتاريخ "
                    f"{_old.get('date')})")
        for nid, n in _old_notes.items():
            if nid not in {x["id"] for x in state.get("moneyNotes", [])} \
                    and n.get("source") != "employee":
                add_notification(
                    state, n["name"], n["name"], "money-note-delete",
                    f"المدير مسح {_note_labels.get(n['type'], n['type'])}"
                    f" {n['amount']} جنيه بتاريخ {n['date']}")
        for l in state.get("leaves", []):
            if l["id"] not in _old_leaves and \
                    l["id"] != MALAK_PERMISSION["id"]:
                add_notification(
                    state, l["name"], l["name"], "leave",
                    f"المدير سجّل لك إجازة/إذن بتاريخ {l['date']}"
                    + (f" — {l['note']}" if l.get("note") else ""))
        for d in state.get("dayStatuses", []):
            if _old_day_statuses.get((d["name"], d["date"])) != \
                    d.get("status"):
                add_notification(
                    state, d["name"], d["name"], "day-status",
                    f"المدير سجّل يوم {d['date']} "
                    f"{DAY_STATUS_LABELS.get(d['status'], d['status'])}")
        for m in state.get("manual", []):
            if m["id"] not in _old_manual:
                add_notification(
                    state, m["name"], m["name"], "manual-punch",
                    f"المدير ضاف لك بصمة يدوية {m['dt']}"
                    + (f" — {m['note']}" if m.get("note") else ""))
        _users = load_users()
        for o in state.get("overrides", []):
            old = _old_overrides.get(o["key"])
            if old != o:
                _nm = _users.get(o["pin"], o["pin"])
                add_notification(
                    state, _nm, _nm, "punch-edit",
                    ("المدير مسح بصمة بتاريخ " + o["origDt"]) if o.get("deleted")
                    else (f"المدير عدّل بصمة من {o['origDt']} إلى {o['newDt']}"))
        for _nm, _sal in (state.get("salaries") or {}).items():
            if _old_salaries.get(_nm) != _sal:
                add_notification(state, _nm, _nm, "salary",
                                 "المدير حدّث مرتبك الشهري")
        return write_state(state)



def import_backup(payload):
    """Replace state wholesale from an exported backup JSON (1.2.12).

    Accepts the dashboard export wrapper {app, state: {...}} or a bare
    state dict (state.json from the backup ZIP). Strictly validated
    BEFORE anything is written: a corrupt/incomplete file raises
    ValueError and the current state is untouched. The current
    password and session secret are always kept — a password/hash in
    the file is never imported. Device punches (attendance.csv) are
    not part of state and are never touched."""
    if not isinstance(payload, dict):
        raise ValueError("backup must be a JSON object")
    incoming = payload.get("state") if isinstance(
        payload.get("state"), dict) else payload
    if not isinstance(incoming, dict):
        raise ValueError("backup has no state object")
    required = ("manual", "rest", "holidays", "leaves", "profiles",
                "overrides", "salaries", "moneyNotes")
    missing = [k for k in required if k not in incoming]
    if missing:
        raise ValueError("backup is incomplete, missing: "
                         + ", ".join(missing))
    with LOCK:
        current = load_state()
        state = {k: (dict(v) if isinstance(v, dict)
                     else list(v) if isinstance(v, list) else v)
                 for k, v in DEFAULT_STATE.items()}
        # manual punches: strict, like a dashboard save
        if not isinstance(incoming["manual"], list):
            raise ValueError("manual must be a list")
        manual = []
        for i, m in enumerate(incoming["manual"]):
            if not isinstance(m, dict) or not str(m.get("name") or "").strip():
                raise ValueError("manual entry needs a name")
            if is_removed(name=m.get("name", "")):
                continue
            raw_dt = str(m.get("dt") or "")
            try:
                datetime.fromisoformat(raw_dt.replace("Z", "+00:00"))
            except ValueError:
                raise ValueError(f"invalid manual date: {raw_dt!r}")
            kind = str(m.get("kind") or "").strip().lower()
            if kind not in ("", "in", "out"):
                raise ValueError("manual kind must be in/out")
            manual.append({"id": str(m.get("id") or f"m-{i}"),
                           "name": str(m.get("name")), "dt": raw_dt,
                           "kind": kind,
                           "note": str(m.get("note") or "")})
        state["manual"] = manual
        if not isinstance(incoming["rest"], dict):
            raise ValueError("rest must be an object")
        for _nm, _days in incoming["rest"].items():
            _vals = _days if isinstance(_days, list) else [_days]
            if any(isinstance(v, bool) or not isinstance(v, int)
                   or v < -1 or v > 6 for v in _vals):
                raise ValueError("invalid rest days in backup")
        state["rest"] = clean_rest_map(incoming["rest"])
        if "restHistory" in incoming:
            if not isinstance(incoming["restHistory"], dict):
                raise ValueError("restHistory must be an object")
            state["restHistory"] = clean_rest_history(
                incoming["restHistory"])
        if not isinstance(incoming["holidays"], list):
            raise ValueError("holidays must be a list")
        holidays = []
        for h in incoming["holidays"]:
            if not isinstance(h, dict) or not _valid_date(h.get("date")):
                raise ValueError("invalid holiday date")
            holidays.append({"date": _valid_date(h.get("date")),
                             "name": str(h.get("name") or "")})
        state["holidays"] = holidays
        if not isinstance(incoming["leaves"], list):
            raise ValueError("leaves must be a list")
        leaves = []
        for i, x in enumerate(incoming["leaves"]):
            if not isinstance(x, dict) or not str(x.get("name") or "").strip():
                raise ValueError("leave entry needs a name")
            if is_removed(name=x.get("name", "")):
                continue
            if not _valid_date(x.get("date")):
                raise ValueError("invalid leave date")
            leaves.append({"id": str(x.get("id") or f"leave-{i}"),
                           "name": str(x.get("name")),
                           "date": _valid_date(x.get("date")),
                           "note": str(x.get("note") or "")})
        state["leaves"] = leaves
        # Strict: a partly-corrupt file is rejected whole (1.2.15),
        # never silently trimmed into a half-import.
        state["profiles"] = _clean_profiles_strict(incoming["profiles"])
        state["overrides"] = _clean_overrides_strict(
            incoming["overrides"])
        salaries = _clean_salaries(incoming["salaries"])
        if salaries is None:
            raise ValueError("salary must be >= 0")
        state["salaries"] = salaries
        notes = _clean_money_notes(incoming["moneyNotes"], strict=True)
        if notes is None:
            raise ValueError("invalid money note in backup")
        state["moneyNotes"] = notes
        for key in ("grace", "dupMinutes"):
            if key in incoming:
                hi = 180 if key == "grace" else 120
                val = _clamp_int(incoming[key], None, 0, hi)
                if val is None:
                    raise ValueError(f"{key} must be a number")
                state[key] = val
        if "moneyRate" in incoming:
            rate = _clean_money(incoming["moneyRate"], None, True)
            if rate is None:
                raise ValueError("moneyRate must be >= 0")
            state["moneyRate"] = rate
        if "moneyMult" in incoming:
            mult = _clean_money(incoming["moneyMult"], None, False)
            if mult is None:
                raise ValueError("moneyMult must be > 0")
            state["moneyMult"] = mult
        for key in ("dupIgnore", "backup", "homeAccess",
                    "notifyEnabled", "notifySound"):
            if key in incoming:
                if not isinstance(incoming[key], bool):
                    raise ValueError(f"{key} must be true/false")
                state[key] = incoming[key]
        if "backupFreq" in incoming:
            state["backupFreq"] = str(incoming["backupFreq"] or "")[:40]
        if "dayStatuses" in incoming:
            cleaned_statuses = _clean_day_statuses(
                incoming["dayStatuses"], strict=True)
            if cleaned_statuses is None:
                raise ValueError("invalid day status in backup")
            state["dayStatuses"] = cleaned_statuses
        else:
            state["dayStatuses"] = current.get("dayStatuses", [])
        # Self-records/notifications come from the file when present;
        # an older backup without them must not wipe current ones.
        if "selfRecords" in incoming:
            records = _clean_self_records(incoming["selfRecords"],
                                          strict=True)
            if records is None:
                raise ValueError("invalid self record in backup")
            state["selfRecords"] = records
        else:
            state["selfRecords"] = current.get("selfRecords", [])
        if "notifications" in incoming:
            if not isinstance(incoming["notifications"], list) or any(
                    not isinstance(n, dict)
                    or not str(n.get("text") or "").strip()
                    or not str(n.get("to") or "").strip()
                    for n in incoming["notifications"]):
                raise ValueError("invalid notification in backup")
            state["notifications"] = _clean_notifications(
                incoming["notifications"])
        else:
            state["notifications"] = current.get("notifications", [])
        # Password/session always stay the current ones (1.2.12), and
        # employee passwords/secret are never imported (1.2.14).
        state["password"] = current.get("password")
        state["sessionSecret"] = current.get("sessionSecret")
        state["employeePasswords"] = current.get("employeePasswords", {})
        state["employeeSecret"] = current.get("employeeSecret")
        state["revokedSessions"] = current.get("revokedSessions", [])
        state["revokedEmployeeSessions"] = current.get(
            "revokedEmployeeSessions", [])
        state["systemNotificationRead"] = current.get(
            "systemNotificationRead", {})
        state["malakThursdayOnly"] = \
            incoming.get("malakThursdayOnly") is True
        state["mohamedTLRename"] = \
            incoming.get("mohamedTLRename") is True
        state["mohamedThursdayFromJan"] = \
            incoming.get("mohamedThursdayFromJan") is True
        state["mohamedWednesdayNormal"] = \
            incoming.get("mohamedWednesdayNormal") is True
        state["mohamedDecWedNormalWorked"] = \
            incoming.get("mohamedDecWedNormalWorked") is True
        # Safety copy of the CURRENT state before replacing it; if it
        # cannot be written the import does not happen (1.2.15).
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        dest = os.path.join(BACKUPS_DIR, f"pre-import-{stamp}")
        os.makedirs(dest, exist_ok=True)
        with open(os.path.join(dest, "state.json"), "wb") as f:
            f.write(_sanitized_state_bytes())
        return write_state(state)


# --------------------------------------------------------------- password
def hash_password(password, salt_hex=None):
    salt = bytes.fromhex(salt_hex) if salt_hex else secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                 salt, 200_000)
    return {"salt": salt.hex(), "hash": digest.hex()}


def password_is_set(state=None):
    state = load_state() if state is None else state
    pw = state.get("password")
    return bool(isinstance(pw, dict) and pw.get("salt") and pw.get("hash"))


def verify_password(password, state=None):
    state = load_state() if state is None else state
    if not password_is_set(state):
        return False
    record = hash_password(str(password or ""), state["password"]["salt"])
    return hmac.compare_digest(record["hash"], state["password"]["hash"])


def set_password_record(record):
    """Set/remove the password under the state lock, rotating the
    session secret so every previously issued session dies (fix 35).
    Returns the new state."""
    with LOCK:
        state = load_state()
        state["password"] = record
        state["sessionSecret"] = secrets.token_hex(32) if record else None
        return write_state(state)


def _session_key(state):
    secret = state.get("sessionSecret") or ""
    pw_hash = (state.get("password") or {}).get("hash", "")
    return hashlib.sha256(f"{secret}:{pw_hash}".encode()).digest()


def make_session_cookie(state):
    """Signed session cookie value: <expiry>.<hmac>. The secret lives
    only in state.json and never leaves via API/backup (fix 35)."""
    if not password_is_set(state):
        return None
    if not state.get("sessionSecret"):
        with LOCK:
            fresh = load_state()
            if password_is_set(fresh) and not fresh.get("sessionSecret"):
                fresh["sessionSecret"] = secrets.token_hex(32)
                state = write_state(fresh)
            else:
                state = fresh
    exp = int(time.time()) + SESSION_TTL_SEC
    jti = secrets.token_hex(8)
    sig = hmac.new(_session_key(state), f"{exp}.{jti}".encode(),
                   hashlib.sha256).hexdigest()
    return f"{exp}.{jti}.{sig}"


def session_cookie_header(value):
    if value is None:
        return (f"{SESSION_COOKIE}=; Path=/; HttpOnly; SameSite=Lax; "
                f"Max-Age=0")
    return (f"{SESSION_COOKIE}={value}; Path=/; HttpOnly; "
            f"SameSite=Lax; Max-Age={SESSION_TTL_SEC}")


def _cookie_value(cookie_header, name):
    value = ""
    for part in str(cookie_header or "").split(";"):
        if "=" in part:
            k, v = part.split("=", 1)
            if k.strip() == name:
                value = v.strip()
    return value


def _session_hash(value):
    return hashlib.sha256(str(value or "").encode()).hexdigest()


def valid_session(cookie_header, state):
    if not password_is_set(state) or not state.get("sessionSecret"):
        return False
    value = _cookie_value(cookie_header, SESSION_COOKIE)
    if not value or _session_hash(value) in (
            state.get("revokedSessions") or []):
        return False  # logged out on the server, not just in the page
    bits = value.split(".")
    if len(bits) == 3:
        exp_text, jti, sig = bits
        signed = f"{exp_text}.{jti}"
    elif len(bits) == 2:  # pre-1.2.15 cookie shape
        exp_text, sig = bits
        signed = exp_text
    else:
        return False
    try:
        exp = int(exp_text)
    except ValueError:
        return False
    if exp < int(time.time()):
        return False
    expected = hmac.new(_session_key(state), signed.encode(),
                        hashlib.sha256).hexdigest()
    return hmac.compare_digest(sig, expected)


def revoke_session(cookie_header, employee=False):
    """Logout that actually kills the session server-side (1.2.15)."""
    name = EMP_SESSION_COOKIE if employee else SESSION_COOKIE
    value = _cookie_value(cookie_header, name)
    if not value:
        return
    key = "revokedEmployeeSessions" if employee else "revokedSessions"
    with LOCK:
        state = load_state()
        revoked = list(state.get(key) or [])
        h = _session_hash(value)
        if h not in revoked:
            revoked.append(h)
            state[key] = revoked[-500:]
            write_state(state)


def pw_rate_limited(key):
    """Seconds left of lockout for this account+IP key, or 0."""
    with _PW_LOCK:
        return max(0, int(_PW_LOCKED_UNTIL.get(key, 0) - time.time()))


def pw_attempt_start(key):
    """Karim (2027-01-01): no login attempt lockout."""
    return 0


def pw_record_failure(key):
    now = time.time()
    with _PW_LOCK:
        fails = [t for t in _PW_FAILURES.get(key, [])
                 if now - t < PW_WINDOW_SEC]
        if len(fails) >= PW_MAX_FAILURES:
            _PW_LOCKED_UNTIL[key] = now + PW_LOCK_SEC


def pw_record_success(key):
    with _PW_LOCK:
        _PW_FAILURES.pop(key, None)
        _PW_LOCKED_UNTIL.pop(key, None)



# ------------------------------------------------------ employee portal
def employee_by_phone(state, phone):
    """Employee name whose profile phone matches, or None."""
    want = normalize_phone(phone)
    if not want:
        return None
    profiles = state.get("profiles") or {}
    for pin, name in load_users().items():
        if normalize_phone((profiles.get(name) or {}).get("phone")) == want:
            return name
    return None


def employee_password_record(state, name):
    """Stored record, or the unified initial 123 (must change)."""
    rec = (state.get("employeePasswords") or {}).get(name)
    if isinstance(rec, dict) and rec.get("salt") and rec.get("hash"):
        return rec
    return None


def verify_employee_password(state, name, password):
    rec = employee_password_record(state, name)
    if rec is None:
        return str(password or "") == "123"
    check = hash_password(str(password or ""), rec["salt"])
    return hmac.compare_digest(check["hash"], rec["hash"])


def employee_must_change(state, name):
    rec = employee_password_record(state, name)
    return True if rec is None else bool(rec.get("mustChange"))


def _employee_secret(state):
    secret = state.get("employeeSecret")
    if not (isinstance(secret, str) and len(secret) >= 32):
        with LOCK:
            fresh = load_state()
            if not (isinstance(fresh.get("employeeSecret"), str)
                    and len(fresh["employeeSecret"]) >= 32):
                fresh["employeeSecret"] = secrets.token_hex(32)
                fresh = write_state(fresh)
            state["employeeSecret"] = fresh["employeeSecret"]
    return state["employeeSecret"]


def _employee_pw_version(state, name):
    rec = employee_password_record(state, name)
    if rec is None:
        return "initial"
    return hashlib.sha256(
        f"{rec.get('salt')}:{rec.get('hash')}".encode()
    ).hexdigest()[:24]


def make_employee_cookie(state, name):
    exp = int(time.time()) + SESSION_TTL_SEC
    who = base64.urlsafe_b64encode(name.encode("utf-8")).decode()
    jti = secrets.token_hex(8)
    # Bound to the current password version: a manager reset or a
    # password change kills every older session (1.2.15).
    sig = hmac.new(_employee_secret(state).encode(),
                   f"{who}.{exp}.{jti}."
                   f"{_employee_pw_version(state, name)}".encode(),
                   hashlib.sha256).hexdigest()
    return f"{who}.{exp}.{jti}.{sig}"


def employee_cookie_header(value):
    if value is None:
        return (f"{EMP_SESSION_COOKIE}=; Path=/; HttpOnly; "
                f"SameSite=Lax; Max-Age=0")
    return (f"{EMP_SESSION_COOKIE}={value}; Path=/; HttpOnly; "
            f"SameSite=Lax; Max-Age={SESSION_TTL_SEC}")


def employee_session_name(cookie_header, state):
    """Employee name from a valid signed employee cookie, or None."""
    secret = state.get("employeeSecret")
    if not (isinstance(secret, str) and len(secret) >= 32):
        return None
    value = _cookie_value(cookie_header, EMP_SESSION_COOKIE)
    if not value or _session_hash(value) in (
            state.get("revokedEmployeeSessions") or []):
        return None
    bits = value.split(".")
    if len(bits) == 4:
        who, exp_text, jti, sig = bits
    elif len(bits) == 3:  # pre-1.2.15 shape: no password binding
        return None
    else:
        return None
    try:
        exp = int(exp_text)
        name = base64.urlsafe_b64decode(who.encode()).decode("utf-8")
    except (ValueError, UnicodeDecodeError):
        return None
    if exp < int(time.time()) or is_removed(name=name):
        return None
    expected = hmac.new(
        secret.encode(),
        f"{who}.{exp}.{jti}.{_employee_pw_version(state, name)}"
        .encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(sig, expected):
        return None
    if name not in set(load_users().values()):
        return None
    return name


def employee_system_notifications(name, punches, state):
    """Computed inbox items: forgotten check-out + before-shift hint
    from the employee's own recent check-in times."""
    out = []
    mine = sorted([p for p in punches if p["name"] == name],
                  key=lambda p: p["dt"])
    now = datetime.now()
    if mine:
        last = mine[-1]
        last_dt = parse_dt_flexible(last["dt"])
        # Odd punch count on the last shift day + old enough = likely
        # a forgotten check-out (device punches have no in/out kind).
        if last_dt and (now - last_dt).total_seconds() > 16 * 3600:
            day_punches = [p for p in mine
                           if p["dt"][:10] == last["dt"][:10]]
            if len(day_punches) % 2 == 1:
                out.append({
                    "id": "sys-missing-" + last["dt"][:10], "to": name,
                    "name": name, "kind": "missing-checkout",
                    "text": "شكلك نسيت تبصم انصراف يوم "
                            + last["dt"][:10]
                            + " — كلّم المدير يظبطها",
                    "at": last["dt"], "read": False, "system": True})
    # Before-shift: median first-punch time of last 14 worked days.
    firsts = {}
    for p in mine:
        day = p["dt"][:10]
        if day not in firsts:
            firsts[day] = p["dt"][11:16]
    recent = [firsts[d] for d in sorted(firsts)[-14:]]
    rest = rest_days_for_month(state.get("restHistory"), name,
                               now.year, now.month,
                               enforce_malak_rest(state.get("rest")).get(name, []))
    if len(recent) >= 3 and now.weekday() not in [
            (d + 6) % 7 for d in rest]:  # JS Sun=0 -> py Mon=0
        minutes = sorted(int(t[:2]) * 60 + int(t[3:]) for t in recent)
        med = minutes[len(minutes) // 2]
        now_min = now.hour * 60 + now.minute
        today = now.strftime("%Y-%m-%d")
        if 0 <= med - now_min <= 120 and today not in firsts:
            out.append({
                "id": "sys-shift-" + today, "to": name, "name": name,
                "kind": "before-shift",
                "text": "شيفتك قرب — معاد حضورك المعتاد حوالي "
                        + f"{med // 60:02d}:{med % 60:02d}",
                "at": now.isoformat(timespec="seconds"),
                "read": False, "system": True})
    return out


# ------------------------------------------------------ honor board
def _honor_shifts(punches, state):
    """Pair punches into shifts exactly like the dashboard's
    buildShifts: duplicate device punches ignored, explicit manual
    in/out honoured, >16h or >4h gap after a possible check-out
    starts a new shift. Returns {name: [(check_in, check_out)]}."""
    dup_ignore = state.get("dupIgnore", True)
    try:
        dup_minutes = float(state.get("dupMinutes", 5))
    except (TypeError, ValueError):
        dup_minutes = 5
    by_name = {}
    for p in punches:
        if is_removed(p.get("pin", ""), p.get("name", "")):
            continue
        try:
            dt = datetime.strptime(p["dt"], "%Y-%m-%d %H:%M:%S")
        except (KeyError, TypeError, ValueError):
            continue
        by_name.setdefault(p["name"], []).append(
            (dt, bool(p.get("manual")), p.get("kind") or ""))
    out = {}
    for name, mine in by_name.items():
        mine.sort(key=lambda x: x[0])
        kept, last_device = [], None
        for dt, manual, kind in mine:
            if (not manual and dup_ignore and last_device is not None
                    and 0 <= (dt - last_device).total_seconds() / 60
                    <= dup_minutes):
                pass  # duplicate: ignored, chain anchor unchanged
            else:
                kept.append((dt, manual, kind))
            if not manual:
                last_device = dt
        shifts, open_shift = [], None

        def close():
            nonlocal open_shift
            if open_shift is None:
                return
            group = open_shift["punches"]
            check_out = (group[-1] if open_shift["explicit_out"]
                         else group[-1] if len(group) > 1 else None)
            if not open_shift["orphan"]:
                shifts.append((open_shift["in"], check_out))
            open_shift = None

        def start(dt, orphan=False):
            nonlocal open_shift
            open_shift = {"in": dt, "punches": [dt],
                          "explicit_out": False, "orphan": orphan}

        for dt, manual, kind in kept:
            if kind == "in":
                close(); start(dt); continue
            if kind == "out":
                if (open_shift is not None and dt >= open_shift["in"]
                        and (dt - open_shift["in"]).total_seconds()
                        / 3600 <= 16):
                    open_shift["punches"].append(dt)
                    open_shift["explicit_out"] = True
                    close()
                else:
                    close(); start(dt, orphan=True); close()
                continue
            if open_shift is None:
                start(dt); continue
            since_in = (dt - open_shift["in"]).total_seconds() / 3600
            gap = (dt - open_shift["punches"][-1]).total_seconds() / 3600
            if since_in > 16 or (len(open_shift["punches"]) > 1
                                 and gap > 4):
                close(); start(dt)
            else:
                open_shift["punches"].append(dt)
        close()
        out[name] = shifts
    return out


def _honor_month(users, punches, state, year, month, now):
    """Commitment ranking for one month, mirroring monthSummary:
    present days, absence (from first data day, rest/holiday/leave
    excluded, today not absent yet) and shortage hours beyond the
    grace. Ranked by attendance rate, then fewer absences, then
    less shortage, then more present days. Names/photos/stats only:
    never salaries or phone numbers."""
    import calendar as _cal
    shifts_by = _honor_shifts(punches, state)
    _rest_fallback = enforce_malak_rest(state.get("rest"))
    holidays = {str(h.get("date") or "")[:10]
                for h in state.get("holidays", [])
                if isinstance(h, dict)}
    leave_days = set()
    for lv in ensure_malak_permission(state.get("leaves", [])):
        if isinstance(lv, dict):
            leave_days.add((lv.get("name"), str(lv.get("date"))[:10]))
    for r in state.get("selfRecords", []):
        if isinstance(r, dict) and r.get("type") in ("leave",
                                                    "permission") \
                and r.get("status", "approved") == "approved":
            leave_days.add((r.get("name"), str(r.get("date"))[:10]))
    # Manager day statuses (1.2.23): rest/official excuse the day,
    # explicit absent counts even on a weekly rest day.
    day_status = {}
    for d in _clean_day_statuses(state.get("dayStatuses")):
        day_status[(d["name"], d["date"])] = d["status"]
        if d["status"] in ("rest", "exam", "medical", "death"):
            leave_days.add((d["name"], d["date"]))
    try:
        grace = float(state.get("grace", 10))
    except (TypeError, ValueError):
        grace = 10
    is_current = (year, month) == (now.year, now.month)
    elapsed = now.day if is_current else _cal.monthrange(year, month)[1]
    first_day = {}
    for p in punches:
        day = str(p.get("dt") or "")[:10]
        if day and (p.get("name") not in first_day
                    or day < first_day[p["name"]]):
            first_day[p["name"]] = day
    for (_nm, _dt) in day_status:
        if _nm not in first_day or _dt < first_day[_nm]:
            first_day[_nm] = _dt
    rows = []
    for pin, name in users.items():
        present, covered, by_day = set(), set(), {}
        for check_in, check_out in shifts_by.get(name, []):
            if (check_out and check_out.date() != check_in.date()
                    and (check_out.year, check_out.month)
                    == (year, month)):
                covered.add(check_out.date())
            if (check_in.year, check_in.month) != (year, month):
                continue
            if check_in > now:
                covered.add(check_in.date())
                continue
            present.add(check_in.date())
            slot = by_day.setdefault(check_in.date(),
                                     {"worked": 0.0, "finished": True})
            if check_out and check_out <= now:
                slot["worked"] += (check_out
                                   - check_in).total_seconds() / 3600
            else:
                slot["finished"] = False
        shortage = 0.0
        rest_days = rest_days_for_month(
            state.get("restHistory"), name, year, month,
            _rest_fallback.get(name, []))
        for day, slot in by_day.items():
            js_day = (day.weekday() + 1) % 7  # JS Sunday=0
            # Karim (2026-12-31): anyone who works their weekly
            # rest day counts a normal day, so shortage applies.
            if (slot["finished"] and slot["worked"] > 0
                    and day.isoformat() not in holidays):
                shortage += round(max(
                    0.0, 8 - slot["worked"] - grace / 60) * 60) / 60
        absent = 0
        if name == "Karim":
            absent = 0
            rows.append({
                "name": name, "pin": pin,
                "photo": (f"/photos/{pin}" if photo_path(pin) else None),
                "present": len(present), "absent": 0,
                "shortage": round(shortage, 2)})
            continue
        first = first_day.get(name)
        for d in range(1, elapsed + 1):
            day = datetime(year, month, d).date()
            if day in present or day in covered:
                continue
            if day_status.get((name, day.isoformat())) == "absent":
                absent += 1
                continue
            if is_current and d == now.day:
                continue
            if not first or day.isoformat() < first:
                continue
            if any(ci.date() < day and (co is None or co.date() >= day)
                   and (datetime(year, month, d) - ci).total_seconds()
                   / 3600 <= 16
                   for ci, co in shifts_by.get(name, [])):
                continue  # overnight shift covers the day
            js_day = (day.weekday() + 1) % 7
            if (js_day in rest_days or day.isoformat() in holidays
                    or (name, day.isoformat()) in leave_days):
                continue
            absent += 1
        rows.append({
            "name": name, "pin": pin,
            "photo": (f"/photos/{pin}" if photo_path(pin) else None),
            "present": len(present), "absent": absent,
            "shortage": round(shortage, 2)})
    rows.sort(key=lambda r: (
        -(r["present"] / (r["present"] + r["absent"]))
        if (r["present"] + r["absent"]) else 0,
        r["absent"], r["shortage"], -r["present"],
        r["name"].lower()))
    for i, r in enumerate(rows):
        r["rank"] = i + 1
    return rows


def honor_board(users, punches, state, now=None):
    """Current month ranking + last month's employee of the month."""
    now = now or datetime.now()
    prev_year, prev_month = ((now.year - 1, 12) if now.month == 1
                             else (now.year, now.month - 1))
    current = _honor_month(users, punches, state,
                           now.year, now.month, now)
    previous = _honor_month(users, punches, state,
                            prev_year, prev_month, now)
    months = {}
    y, m = 2026, 11
    while (y, m) <= (now.year, now.month):
        months[f"{y:04d}-{m:02d}"] = _honor_month(
            users, punches, state, y, m, now)
        m += 1
        if m > 12:
            y, m = y + 1, 1
    return {
        "month": f"{now.year:04d}-{now.month:02d}",
        "ranking": current,
        "months": months,
        "previousMonth": f"{prev_year:04d}-{prev_month:02d}",
        "previousWinner": previous[0] if previous else None,
    }


def employee_api_data(name):
    """Only this employee's data: punches, salary, notes, records,
    leaves, profile, notifications. Nothing about anyone else."""
    with LOCK:
        users = load_users()
        state = load_state()
        punches = (apply_overrides(load_punches(users), state)
                   + manual_punches(state))
    for p in punches:
        if p.get("name") == "11":
            p["name"] = "Om Ahmed"
    pin = next((p for p, n in users.items() if n == name), "")
    mine = sorted([p for p in punches if p["name"] == name],
                  key=lambda p: p["dt"])
    prof = (state.get("profiles") or {}).get(name) or {}
    notes = [n for n in state.get("notifications", [])
             if n.get("to") == name]
    _sys = employee_system_notifications(name, mine, state)
    _read_sys = set((state.get("systemNotificationRead") or {})
                    .get(name) or [])
    for _n in _sys:
        _n["read"] = _n["id"] in _read_sys
    notes = notes + _sys
    notes.sort(key=lambda n: n.get("at") or "", reverse=True)
    return {
        "employee": {"pin": pin, "name": name,
                     "photo": (f"/photos/{pin}" if pin and photo_path(pin)
                               else None)},
        "punches": mine,
        "state": {
            "rest": {name: enforce_malak_rest(
                state.get("rest")).get(name, [])},
            "restHistory": {name: (state.get("restHistory") or {})
                            .get(name, [])},
            "mohamedThursdayFromJan": bool(
                state.get("mohamedThursdayFromJan")),
            "mohamedWednesdayNormal": bool(
                state.get("mohamedWednesdayNormal")),
            "mohamedDecWedNormalWorked": bool(
                state.get("mohamedDecWedNormalWorked")),
            "holidays": state.get("holidays", []),
            "grace": state.get("grace", 10),
            "dupIgnore": state.get("dupIgnore", True),
            "dupMinutes": state.get("dupMinutes", 5),
            "leaves": [l for l in state.get("leaves", [])
                       if l.get("name") == name],
            "dayStatuses": [d for d in state.get("dayStatuses", [])
                            if d.get("name") == name],
            "profiles": {name: {"phone": prof.get("phone", ""),
                                "notes": prof.get("notes", ""),
                                "vacationMonthlyAllowance": prof.get(
                                    "vacationMonthlyAllowance", 4),
                                "fixedSalary": prof.get("fixedSalary")
                                    if isinstance(prof.get("fixedSalary"), bool)
                                    else name == "Malak.Ehab",
                                "payMethod": prof.get("payMethod", "instapay"),
                                "instapayLink": prof.get("instapayLink", ""),
                                "walletNumber": prof.get("walletNumber", "")}},
            "salaries": ({name: state["salaries"][name]}
                         if name in (state.get("salaries") or {}) else {}),
            "moneyNotes": [n for n in state.get("moneyNotes", [])
                           if n.get("name") == name],
            "selfRecords": [r for r in state.get("selfRecords", [])
                            if r.get("name") == name],
            "notifications": notes,
            "stateVersion": state.get("stateVersion", 0),
            "malakThursdayOnly": bool(state.get("malakThursdayOnly")),
        },
        "honor": honor_board(users, punches, state),
        "serverTime": datetime.now().isoformat(timespec="seconds"),
        "mustChange": employee_must_change(state, name),
    }


def manual_punches(state):
    out = []
    for m in state.get("manual", []):
        if is_removed(name=m.get("name", "")):
            continue
        raw = str(m.get("dt") or "")
        # New dashboard sends local wall-clock ISO (no timezone).
        # Old saves used toISOString() (UTC, ends with Z): convert those
        # to gym-PC local time instead of shifting the punch by hours.
        try:
            parsed = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        except ValueError:
            continue
        if parsed.tzinfo is not None:
            parsed = parsed.astimezone().replace(tzinfo=None)
        dt = parsed.strftime("%Y-%m-%d %H:%M:%S")
        kind = str(m.get("kind") or "").strip().lower()
        out.append({"id": m.get("id"), "name": m.get("name"), "pin": "",
                    "dt": dt, "origDt": dt, "status": "", "key": "",
                    "kind": kind if kind in ("in", "out") else "",
                    "manual": True, "edited": False,
                    "note": m.get("note") or "بصمة يدوية"})
    return out


# ----------------------------------------------------------------- backup
def backup_info():
    dates = []
    if os.path.isdir(BACKUPS_DIR):
        for name in os.listdir(BACKUPS_DIR):
            if re.fullmatch(r"\d{4}-\d{2}-\d{2}", name) and os.path.isdir(os.path.join(BACKUPS_DIR, name)):
                dates.append(name)
    dates.sort()
    return {"lastBackup": dates[-1] if dates else None, "backupCount": len(dates)}


def _sanitized_state_bytes():
    """state.json for backups: no password hash, no session secret."""
    state = load_state()
    state.pop("password", None)
    state.pop("sessionSecret", None)
    state.pop("employeePasswords", None)
    state.pop("employeeSecret", None)
    state.pop("revokedSessions", None)
    state.pop("revokedEmployeeSessions", None)
    state.pop("systemNotificationRead", None)
    return json.dumps(state, ensure_ascii=False, indent=1).encode("utf-8")


def make_backup(force=False):
    """Copy attendance/state/users/photos into backups/YYYY-MM-DD
    once per day. The backed-up state never contains the password
    hash or session secret. Missing source files are created fresh
    (header-only CSV / current state) so a backup is never empty.
    Keeps the newest 30 daily folders. Returns (date, created)."""
    today = datetime.now().strftime("%Y-%m-%d")
    dest = os.path.join(BACKUPS_DIR, today)
    with LOCK:
        if os.path.isdir(dest) and not force:
            return today, False
        os.makedirs(dest, exist_ok=True)
        for src, header in ((ATT_CSV, "pin,datetime,status,verify,raw\r\n"),
                            (USERS_CSV, "pin,name\r\n")):
            target = os.path.join(dest, os.path.basename(src))
            if os.path.exists(src) and os.path.getsize(src) > 0:
                shutil.copy2(src, target)
            else:
                with open(target, "w", encoding="utf-8-sig",
                          newline="") as f:
                    f.write(header)
        with open(os.path.join(dest, "state.json"), "wb") as f:
            f.write(_sanitized_state_bytes())
        photos_dest = os.path.join(dest, "photos")
        os.makedirs(photos_dest, exist_ok=True)
        current_photos = set()
        if os.path.isdir(PHOTOS_DIR):
            for name in os.listdir(PHOTOS_DIR):
                src = os.path.join(PHOTOS_DIR, name)
                if os.path.isfile(src):
                    current_photos.add(name)
                    shutil.copy2(src, os.path.join(photos_dest, name))
        # A deleted photo must not live on in the backup ZIP (1.2.15).
        for name in os.listdir(photos_dest):
            if name not in current_photos:
                stale = os.path.join(photos_dest, name)
                if os.path.isfile(stale):
                    os.remove(stale)
        try:
            dates = sorted(n for n in os.listdir(BACKUPS_DIR)
                           if re.fullmatch(r"\d{4}-\d{2}-\d{2}", n))
            for old in dates[:-30]:
                shutil.rmtree(os.path.join(BACKUPS_DIR, old),
                              ignore_errors=True)
        except OSError:
            pass
    print(f"Daily backup saved: backups/{today}/", flush=True)
    return today, True


def backup_loop():
    while True:
        try:
            if load_state().get("backup", True):
                make_backup()
        except Exception as exc:  # never kill the server for a backup
            print(f"Backup failed: {exc}", flush=True)
        time.sleep(3600)


def latest_backup_zip():
    """Fresh full backup, zipped. Always regenerated at download so
    missing/stale files can never produce an empty zip (fix 32)."""
    with LOCK:
        date, _ = make_backup(force=True)
        folder = os.path.join(BACKUPS_DIR, date)
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
            for name in ("attendance.csv", "state.json", "users.csv"):
                path = os.path.join(folder, name)
                if os.path.exists(path):
                    z.write(path, arcname=name)
            photos = os.path.join(folder, "photos")
            if os.path.isdir(photos):
                for name in sorted(os.listdir(photos)):
                    z.write(os.path.join(photos, name),
                            arcname=f"photos/{name}")
        payload = buf.getvalue()
        if len(payload) < 100:  # cannot happen; never serve empty zip
            raise OSError("backup zip would be empty")
        return date, payload


# ------------------------------------------------------------------ photos
def photo_path(pin):
    pin = normalize_pin(pin)
    if not re.fullmatch(r"\d{1,10}", pin) or is_removed(pin):
        return None
    for ext in ("jpg", "png", "webp"):
        path = os.path.join(PHOTOS_DIR, f"{pin}.{ext}")
        if os.path.exists(path):
            return path
    return None


def save_photo(pin, data_url):
    pin = normalize_pin(pin)
    if not re.fullmatch(r"\d{1,10}", pin) or is_removed(pin):
        raise ValueError("bad pin")
    m = re.fullmatch(r"data:image/(jpeg|png|webp);base64,([A-Za-z0-9+/=\s]+)", data_url or "")
    if not m:
        raise ValueError("bad image")
    raw = base64.b64decode(m.group(2), validate=False)
    if len(raw) > 3 * 1024 * 1024:
        raise ValueError("image too large")
    kind = m.group(1)
    if kind == "jpeg" and not raw.startswith(b"\xff\xd8"):
        raise ValueError("bad jpeg")
    if kind == "png" and not raw.startswith(b"\x89PNG"):
        raise ValueError("bad png")
    if kind == "webp" and not (raw[:4] == b"RIFF" and raw[8:12] == b"WEBP"):
        raise ValueError("bad webp")
    ext = "jpg" if kind == "jpeg" else kind
    os.makedirs(PHOTOS_DIR, exist_ok=True)
    with LOCK:
        for old_ext in ("jpg", "png", "webp"):
            old = os.path.join(PHOTOS_DIR, f"{pin}.{old_ext}")
            if os.path.exists(old):
                os.remove(old)
        tmp = os.path.join(PHOTOS_DIR, f"{pin}.{ext}.tmp")
        with open(tmp, "wb") as f:
            f.write(raw)
        os.replace(tmp, os.path.join(PHOTOS_DIR, f"{pin}.{ext}"))
    return f"/photos/{pin}?v={int(time.time())}"


# ------------------------------------------------------------------- data
def apply_overrides(punches, state):
    """Apply Karim's punch edits/deletes (state.json overrides) on top
    of raw device punches. The original row stays in attendance.csv;
    an edited punch shows at its new time and a deleted punch never
    shows again, even if the terminal re-sends the same punch."""
    by_key = {}
    for o in state.get("overrides", []):
        if isinstance(o, dict) and o.get("key"):
            by_key[o["key"]] = o
    out = []
    for p in punches:
        o = by_key.get(p.get("key"))
        if o:
            if o.get("deleted"):
                continue
            p = dict(p)
            p["dt"] = o["newDt"]
            p["edited"] = True
            if o.get("note"):
                p["note"] = o["note"]
        out.append(p)
    return out


# ---------------------------------------------------------- auto-update
def _version_tuple(v):
    parts = []
    for piece in str(v).strip().lstrip("v").split("."):
        digits = "".join(ch for ch in piece if ch.isdigit())
        parts.append(int(digits) if digits else 0)
    return tuple(parts) or (0,)


def update_info():
    return dict(UPDATE_INFO)


def _set_update(status, error=None, available=None):
    UPDATE_INFO["status"] = status
    UPDATE_INFO["error"] = error
    if available is not None:
        UPDATE_INFO["availableVersion"] = available
    key = (status, error, UPDATE_INFO["availableVersion"])
    if key != _UPDATE_LAST_LOGGED[0]:
        _UPDATE_LAST_LOGGED[0] = key
        print(f"Update check: {status}"
              + (f" ({error})" if error else ""), flush=True)


def _cache_bust(url):
    """Unique query per fetch so no CDN/proxy cache can hide a new
    release behind an old version.json or old code files (1.2.9:
    the gym PC kept seeing 1.2.7 as 'latest' from a cached raw URL).
    Nanosecond time + random suffix: different on every check, even
    two checks inside the same second."""
    sep = "&" if "?" in url else "?"
    return f"{url}{sep}t={time.time_ns()}-{secrets.token_hex(4)}"


def _fetch(url, max_bytes):
    req = urllib.request.Request(
        url, headers={"User-Agent": f"FHG-Attendence/{APP_VERSION}",
                      "Cache-Control": "no-cache, no-store, max-age=0",
                      "Pragma": "no-cache"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = resp.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("download too large")
    return data


def _validate_update(manifest, files):
    """Raise ValueError unless the downloaded code is exactly the code
    version.json promised (hash/size/syntax/version, static only)."""
    meta = manifest.get("files") or {}
    for name in UPDATE_FILES:
        info = meta.get(name) or {}
        data = files[name]
        if info.get("size") is not None and int(info["size"]) != len(data):
            raise ValueError(f"{name}: size mismatch")
        digest = hashlib.sha256(data).hexdigest()
        if not info.get("sha256") or info["sha256"].lower() != digest:
            raise ValueError(f"{name}: sha256 mismatch")
    server_src = files["server.py"].decode("utf-8")
    compile(server_src, "server.py", "exec")  # syntax check
    m = re.search(r'APP_VERSION\s*=\s*"([^"]+)"', server_src)
    if not m or m.group(1) != str(manifest.get("version")):
        raise ValueError("server.py version does not match version.json")
    dash = files["dashboard.html"].decode("utf-8")
    if ("FHG Attendence" not in dash or "__GYM_BOOT__" not in dash
            or "</html>" not in dash):
        raise ValueError("dashboard.html does not look like the dashboard")
    dm = re.search(r'APP_VERSION\s*=\s*"([^"]+)"', dash)
    if not dm or dm.group(1) != str(manifest.get("version")):
        raise ValueError("dashboard.html version does not match "
                         "version.json")
    # Static checks only (size/hash/syntax/version above): downloaded
    # code is NEVER executed during validation (1.2.15).


def _restart_server():
    print("Restarting with the updated code...", flush=True)
    try:
        sys.stdout.flush()
    except Exception:
        pass
    os.execv(sys.executable,
             [sys.executable, os.path.join(BASE, "server.py")]
             + sys.argv[1:])


def check_for_update(manual=False, restart=True):
    """One update check. Returns update_info(). On a valid newer
    version: back up old code, replace code files only, restart."""
    if not UPDATE_LOCK.acquire(blocking=False):
        return update_info()
    try:
        UPDATE_INFO["lastCheck"] = datetime.now().isoformat(
            timespec="seconds")
        _set_update("checking")
        manifest = json.loads(_fetch(
            _cache_bust(f"{UPDATE_BASE_URL}version.json"), 65536)
            .decode("utf-8"))
        new_version = str(manifest.get("version") or "")
        if not new_version:
            raise ValueError("version.json has no version")
        if _version_tuple(new_version) <= _version_tuple(APP_VERSION):
            _record_update_result(True)
            _set_update("up-to-date", available=new_version)
            return update_info()
        limits = {"server.py": 2_000_000, "dashboard.html": 5_000_000}
        files = {name: _fetch(_cache_bust(f"{UPDATE_BASE_URL}{name}"),
                               limits[name]) for name in UPDATE_FILES}
        _validate_update(manifest, files)
        # Back up the current code before touching anything.
        backup_dir = os.path.join(
            CODE_BACKUPS_DIR,
            f"v{APP_VERSION}-" + datetime.now().strftime("%Y%m%d-%H%M%S"))
        os.makedirs(backup_dir, exist_ok=True)
        for name in UPDATE_FILES:
            src = os.path.join(BASE, name)
            if os.path.exists(src):
                shutil.copy2(src, os.path.join(backup_dir, name))
        staging = os.path.join(BASE, ".update-staging")
        os.makedirs(staging, exist_ok=True)
        try:
            for name in UPDATE_FILES:
                tmp = os.path.join(staging, name + ".new")
                with open(tmp, "wb") as f:
                    f.write(files[name])
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp, os.path.join(BASE, name))
        except Exception:
            # Roll back both code files from the backup just made.
            for name in UPDATE_FILES:
                saved = os.path.join(backup_dir, name)
                if os.path.exists(saved):
                    shutil.copy2(saved, os.path.join(BASE, name))
            raise
        _record_update_result(True)
        _set_update("updating", available=new_version)
        print(f"Updated code {APP_VERSION} -> {new_version}; "
              f"old code backed up in {backup_dir}", flush=True)
        if restart:
            threading.Timer(1.5, _restart_server).start()
        return update_info()
    except Exception as exc:  # network down, repo not published yet, bad file
        _record_update_result(False)
        _set_update("error", error=str(exc)[:200])
        return update_info()
    finally:
        UPDATE_LOCK.release()


def update_loop():
    time.sleep(min(10, UPDATE_INTERVAL_SEC))
    while True:
        try:
            check_for_update()
        except Exception as exc:
            print(f"Update loop error: {exc}", flush=True)
        time.sleep(_update_delay())


def api_data():
    with LOCK:
        users = load_users()
        state = load_state()
        punches = (apply_overrides(load_punches(users), state)
                   + manual_punches(state))
    for p in punches:
        if p.get("name") == "11":
            p["name"] = "Om Ahmed"
    punches.sort(key=lambda p: p["dt"])
    employees = [{"pin": pin, "name": name,
                  "photo": (f"/photos/{pin}" if photo_path(pin) else None)}
                 for pin, name in sorted(users.items(),
                                         key=lambda x: (len(x[0]), x[0]))]
    known = {e["name"] for e in employees}
    for p in punches:  # unknown pin still shows instead of disappearing
        if is_removed(p["pin"], p["name"]):
            continue
        if p["name"] not in known:
            employees.append({"pin": p["pin"], "name": p["name"],
                              "photo": (f"/photos/{p['pin']}" if photo_path(p["pin"]) else None)})
            known.add(p["name"])
    public_state = {k: v for k, v in state.items()
                    if k not in ("password", "sessionSecret",
                                 "employeePasswords", "employeeSecret",
                                 "revokedSessions",
                                 "revokedEmployeeSessions",
                                 "systemNotificationRead")}
    public_state["pwSet"] = password_is_set(state)
    _emp_pw = state.get("employeePasswords") or {}
    public_state["employeeAccounts"] = {
        e["name"]: {
            "mustChange": (_emp_pw.get(e["name"]) or {}).get(
                "mustChange", True),
            "hasPhone": bool(normalize_phone(
                (state.get("profiles") or {}).get(e["name"], {})
                .get("phone")))}
        for e in employees}
    return {
        "employees": employees,
        "punches": punches,
        "honor": honor_board(users, punches, state),
        "state": public_state,
        "stateVersion": state["stateVersion"],
        "firstDay": punches[0]["dt"][:10] if punches else None,
        "lastPunch": punches[-1]["dt"] if punches else None,
        "deviceSeen": LAST_DEVICE_SEEN.isoformat(timespec="seconds") if LAST_DEVICE_SEEN else None,
        "serverTime": datetime.now().isoformat(timespec="seconds"),
        "backup": backup_info(),
        "update": update_info(),
    }


def boot_json(data):
    """JSON safe to inline in a <script>: <, > and & are escaped so a
    note like <!--<script> can never break the page (1.2.15)."""
    return (json.dumps(data, ensure_ascii=False)
            .replace("&", "\\u0026").replace("<", "\\u003c")
            .replace(">", "\\u003e"))


def locked_boot_data(setup_required=False):
    """Dashboard boot with NO data, for the lock screen (fix 35):
    the page loads, sees pwSet=true + locked=true, shows the lock,
    and only after a successful verify (session cookie) does a
    reload / /api/data return real employees and punches."""
    state = load_state()
    public = {k: (dict(v) if isinstance(v, dict)
                  else list(v) if isinstance(v, list) else v)
              for k, v in DEFAULT_STATE.items()
              if k not in ("password", "sessionSecret",
                           "employeePasswords", "employeeSecret",
                           "revokedSessions",
                           "revokedEmployeeSessions",
                           "systemNotificationRead")}
    public["rest"] = {}
    public["restHistory"] = {}
    public["leaves"] = []
    public["dayStatuses"] = []
    public["moneyNotes"] = []
    public["selfRecords"] = []
    public["notifications"] = []
    public["pwSet"] = password_is_set(state)
    public["stateVersion"] = state["stateVersion"]
    return {"employees": [], "punches": [], "state": public,
            "stateVersion": state["stateVersion"], "locked": True,
            "setupRequired": bool(setup_required),
            "firstDay": None, "lastPunch": None, "deviceSeen": None,
            "serverTime": datetime.now().isoformat(timespec="seconds"),
            "backup": {"lastBackup": None, "backupCount": 0},
            "update": update_info()}


def dashboard_html(locked=False, setup_required=False):
    with open(DASHBOARD_HTML, encoding="utf-8") as f:
        page = f.read()
    data = (locked_boot_data(setup_required=setup_required)
            if locked else api_data())
    return page.replace("/*__GYM_BOOT__*/null",
                        boot_json(data)).encode("utf-8")



def compressed_photo_data_url(path):
    """Embed employee photos small: resize to max 480px JPEG q72 when
    Pillow is available; otherwise fall back to the original bytes.
    (New uploads are already canvas-resized in the dashboard.)"""
    ext = path.rsplit(".", 1)[-1]
    mime = {"jpg": "image/jpeg", "png": "image/png",
            "webp": "image/webp"}[ext]
    with open(path, "rb") as f:
        raw = f.read()
    try:
        from PIL import Image, ImageOps
        img = Image.open(io.BytesIO(raw))
        img = ImageOps.exif_transpose(img).convert("RGB")
        img.thumbnail((480, 480))
        buf = io.BytesIO()
        img.save(buf, "JPEG", quality=72, optimize=True)
        small = buf.getvalue()
        if len(small) < len(raw):
            return "data:image/jpeg;base64," + base64.b64encode(small).decode()
    except Exception:
        pass
    return "data:" + mime + ";base64," + base64.b64encode(raw).decode()


def offline_snapshot_html():
    """Single self-contained HTML identical to the live dashboard at
    click moment: current punches/state/photos embedded, time frozen
    at serverTime so present-now matches, no external requests, and
    editing surfaces removed, forms disabled, and a banner
    shows the snapshot creation time (snapshotAt)."""
    data = api_data()
    data["snapshot"] = True
    snapshot_at = datetime.now().isoformat(timespec="seconds")
    data["snapshotAt"] = snapshot_at
    if isinstance(data.get("state"), dict):
        data["state"]["pwSet"] = False
        # Inbox is private; self-records stay as display data.
        data["state"]["notifications"] = []
    for emp in data.get("employees", []):
        path = photo_path(emp.get("pin", ""))
        emp["photo"] = compressed_photo_data_url(path) if path else None
    with open(DASHBOARD_HTML, encoding="utf-8") as f:
        page = f.read()
    # No external requests: drop web-font links (system font fallback).
    page = re.sub(r'<link[^>]+fonts\.(googleapis|gstatic)\.com[^>]*>\s*', "", page)
    # Remove editing surfaces entirely: settings/manual/rest views,
    # their nav entries, and the lock overlay.
    for view in ("settings", "manual", "rest"):
        page = re.sub(r'<section class="view" id="view-' + view + r'"[^>]*>.*?</section>\s*',
                      "", page, flags=re.S)
        page = re.sub(r'<button[^>]*data-view="' + view + r'"[^>]*>.*?</button>\s*',
                      "", page, flags=re.S)
    page = re.sub(r'<div class="overlay" id="lock"[^>]*>.*?</div>\s*</div>\s*',
                  "", page, flags=re.S)
    page = page.replace("تنزيل نسخة أوفلاين", "")
    # Visible creation time + forms disabled in the snapshot itself,
    # so nobody mistakes it for live data or edits into the void.
    banner = (
        '<div id="snapshot-banner" style="position:sticky;top:0;'
        'z-index:9999;background:#111;color:#f5c518;padding:8px 12px;'
        'font:14px sans-serif;text-align:center">'
        f'نسخة أوفلاين — البيانات كما كانت وقت إنشائها: {snapshot_at}'
        '</div>')
    page = re.sub(r"(<body[^>]*>)", r"\1" + banner.replace("\\", "\\\\"),
                  page, count=1)
    # Only editing forms are disabled; search/date/month controls
    # (toolbar, month-detail controls, money month) keep working in
    # the offline snapshot (1.2.15).
    disable = (
        "<script>document.addEventListener('DOMContentLoaded',function(){"
        "document.querySelectorAll('form').forEach(function(f){"
        "if(f.id==='toolbar'||f.id==='monthdetail-controls')return;"
        "f.addEventListener('submit',function(e){e.preventDefault();});"
        "f.querySelectorAll('input,button,select,textarea')"
        ".forEach(function(el){el.disabled=true;});});"
        "['money-clear-all'].forEach(function(id){"
        "var el=document.getElementById(id);if(el)el.disabled=true;});"
        "});</script>")
    if "</body>" in page:
        page = page.replace("</body>", disable + "</body>", 1)
    else:
        page += disable
    page = page.replace("/*__GYM_BOOT__*/null", boot_json(data))
    return page.encode("utf-8")

def redact_removed(text):
    """Drop terminal lines belonging to removed employees before the
    raw log is written, so their punches are not stored anywhere.
    Pin/name matching is normalized (02, Hassan., spaces)."""
    kept = []
    for line in text.splitlines():
        first = line.strip().split("\t")[0].strip()
        if is_removed(first):
            continue
        m = re.search(r"(?i)PIN=([^\t ]+)", line)
        if m and is_removed(m.group(1)):
            continue
        m = re.search(r"(?i)Name=([^\t]+?)(?=\t[A-Za-z_]+=|$)", line)
        if m and is_removed(name=m.group(1)):
            continue
        kept.append(line)
    return "\n".join(kept)


# ------------------------------------------------------- startup purge
def purge_removed():
    """One-time-safe cleanup run on every startup: remove removed employees'
    rows from attendance.csv / users.csv / state.json / raw.log.
    Other rows are preserved as-is; files are replaced atomically.
    Karim keeps attendance-backup-2026-12-29.csv as the safety copy."""
    removed = 0
    with LOCK:
        if os.path.exists(ATT_CSV):
            with open(ATT_CSV, newline="", encoding="utf-8-sig") as f:
                rows = list(csv.reader(f))
            if rows:
                header, body = rows[0], rows[1:]
                kept = [r for r in body
                        if not (r and is_removed(r[0].strip()))]
                removed += len(body) - len(kept)
                if len(kept) != len(body):
                    tmp = ATT_CSV + ".tmp"
                    with open(tmp, "w", newline="", encoding="utf-8-sig") as f:
                        w = csv.writer(f)
                        w.writerow(header)
                        w.writerows(kept)
                    os.replace(tmp, ATT_CSV)
        if os.path.exists(USERS_CSV):
            with open(USERS_CSV, newline="", encoding="utf-8-sig") as f:
                rows = list(csv.reader(f))
            if rows:
                header, body = rows[0], rows[1:]
                kept = [r for r in body if not (
                    r and is_removed(r[0].strip(),
                                     r[1].strip() if len(r) > 1 else ""))]
                if len(kept) != len(body):
                    tmp = USERS_CSV + ".tmp"
                    with open(tmp, "w", newline="", encoding="utf-8-sig") as f:
                        w = csv.writer(f)
                        w.writerow(header)
                        w.writerows(kept)
                    os.replace(tmp, USERS_CSV)
        if os.path.exists(RAW_LOG):
            with open(RAW_LOG, encoding="utf-8", errors="replace") as f:
                original = f.read()
            cleaned = redact_removed(original)
            if cleaned + ("\n" if cleaned else "") != original:
                tmp = RAW_LOG + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    f.write(cleaned + ("\n" if cleaned else ""))
                os.replace(tmp, RAW_LOG)
    # state.json: load_state already strips removed manual/rest.
    # Only write when normalization actually changes something, so a
    # plain restart never bumps stateVersion (1.2.15).
    if os.path.exists(STATE_JSON):
        try:
            with open(STATE_JSON, encoding="utf-8") as f:
                raw_state = json.load(f)
            normalized = load_state()
            if not isinstance(raw_state, dict) or json.dumps(
                    raw_state, sort_keys=True, ensure_ascii=False) != \
                    json.dumps(normalized, sort_keys=True,
                               ensure_ascii=False):
                write_state(normalized)
        except (ValueError, OSError):
            pass
    if removed:
        print(f"Purged {removed} punch(es) of removed employee(s) "
              f"from attendance.csv", flush=True)
    return removed


# --------------------------------------------------------- import merge
USERS_IMPORT_CSV = os.path.join(BASE, "users-import.csv")
IMPORT_REPORT = os.path.join(BASE, "attendance-import-report.txt")


def _read_delimited(path):
    """Read a CSV that may be comma-, semicolon- or tab-delimited
    (fix 27). Returns list of rows."""
    with open(path, newline="", encoding="utf-8-sig") as f:
        text = f.read()
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines:
        return []
    first = lines[0]
    delim = max((",", ";", "\t"), key=lambda d: first.count(d))
    return [r for r in csv.reader(io.StringIO(text), delimiter=delim)
            if r and any(c.strip() for c in r)]


def _merge_users_import():
    """Optional users-import.csv (pin,name; comma or semicolon)
    sitting next to server.py is merged into users.csv (fix 27)."""
    if not os.path.exists(USERS_IMPORT_CSV):
        return 0
    try:
        rows = _read_delimited(USERS_IMPORT_CSV)
    except OSError as exc:
        print(f"Could not read users-import.csv ({exc}); left in place",
              flush=True)
        return 0
    if rows and "pin" in [c.strip().lower() for c in rows[0]]:
        header = [c.strip().lower() for c in rows[0]]
        pi, ni = header.index("pin"), (header.index("name")
                                       if "name" in header else 1)
        rows = rows[1:]
    else:
        pi, ni = 0, 1
    count = 0
    for row in rows:
        pin = normalize_pin(row[pi]) if pi < len(row) else ""
        name = row[ni].strip() if ni < len(row) else ""
        if pin and name and not is_removed(pin, name):
            save_user(pin, name)
            count += 1
    target = os.path.join(BASE, "users-import-merged.csv")
    if os.path.exists(target):
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        target = os.path.join(BASE, f"users-import-merged-{stamp}.csv")
    try:
        os.replace(USERS_IMPORT_CSV, target)
    except OSError:
        pass
    print(f"Merged {count} user(s) from users-import.csv", flush=True)
    return count


def merge_import():
    """Merge attendance-import.csv into attendance.csv at startup.

    Comma/semicolon/tab delimiters and 'T'-separated or seconds-less
    datetimes are accepted and normalized; dedupe uses the unified
    key; removed pins are skipped; a 'name' column (or a separate
    users-import.csv) creates/updates employees by pin. A detailed
    report is written to attendance-import-report.txt and printed.
    If every row failed, the import file is KEPT in place for a
    retry instead of being renamed away (fix 27)."""
    _merge_users_import()
    if not os.path.exists(IMPORT_CSV):
        return 0
    try:
        rows = _read_delimited(IMPORT_CSV)
    except OSError as exc:
        print(f"Could not read attendance-import.csv ({exc}); "
              f"left in place, nothing imported", flush=True)
        return 0

    idx = {"pin": 0, "datetime": 1, "status": 2, "verify": 3,
           "raw": 4, "name": -1}
    if rows:
        header = [c.strip().lower() for c in rows[0]]
        if "pin" in header and "datetime" in header:
            idx = {name: (header.index(name) if name in header else -1)
                   for name in idx}
            rows = rows[1:]

    def cell(row, name):
        i = idx[name]
        return row[i].strip() if 0 <= i < len(row) else ""

    imported = duplicates = removed = 0
    failures = []
    try:
        with LOCK:
            keys = existing_keys()
            users = load_users()
            new_rows = []
            new_users = {}
            for lineno, row in enumerate(rows, start=2):
                pin = normalize_pin(cell(row, "pin"))
                when_raw = cell(row, "datetime")
                when = normalize_dt(when_raw)
                status = normalize_status(cell(row, "status"))
                verify = cell(row, "verify")
                name = cell(row, "name")
                if not pin or not when_raw:
                    failures.append(f"line {lineno}: missing pin/datetime: {row}")
                    continue
                if is_removed(pin, name):
                    removed += 1
                    continue
                if when is None:
                    failures.append(
                        f"line {lineno}: invalid datetime {when_raw!r}: {row}")
                    continue
                if name and users.get(pin) != name:
                    new_users[pin] = name
                key = punch_key(pin, when, status)
                if key in keys:
                    duplicates += 1
                    continue
                keys.add(key)
                raw = cell(row, "raw") or "\t".join(
                    x for x in (pin, when, status, verify) if x != "")
                new_rows.append([pin, when, status, verify, raw])
            if new_rows:
                need_header = (not os.path.exists(ATT_CSV)
                               or os.path.getsize(ATT_CSV) == 0)
                with open(ATT_CSV, "a", newline="",
                          encoding="utf-8-sig") as f:
                    w = csv.writer(f)
                    if need_header:
                        w.writerow(["pin", "datetime", "status",
                                    "verify", "raw"])
                    w.writerows(new_rows)
                imported = len(new_rows)
            for pin, name in new_users.items():
                save_user(pin, name)
            all_failed = bool(failures) and imported == 0 and duplicates == 0
            report = [
                f"attendance-import report {datetime.now().isoformat(timespec='seconds')}",
                f"rows: {len(rows)} imported: {imported} "
                f"duplicates: {duplicates} removed-employee: {removed} "
                f"invalid: {len(failures)} users-created/updated: {len(new_users)}",
            ] + failures
            if all_failed:
                report.append("ALL rows failed: attendance-import.csv "
                              "kept in place for retry")
            try:
                with open(IMPORT_REPORT, "w", encoding="utf-8") as f:
                    f.write("\n".join(report) + "\n")
            except OSError:
                pass
            if all_failed:
                print("Import FAILED for every row; file kept in place. "
                      + "; ".join(failures[:5]), flush=True)
                return 0
            target = IMPORT_MERGED_CSV
            if os.path.exists(target):
                stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
                target = os.path.join(
                    BASE, f"attendance-import-merged-{stamp}.csv")
            os.replace(IMPORT_CSV, target)
    except OSError as exc:
        print(f"Import merge failed ({exc}); attendance-import.csv "
              f"left in place", flush=True)
        return 0
    print(f"Imported {imported} punch(es) from attendance-import.csv "
          f"into attendance.csv "
          f"({duplicates} duplicate(s) skipped, "
          f"{removed} removed-employee row(s) skipped, "
          f"{len(failures)} invalid row(s) skipped, "
          f"report: attendance-import-report.txt); "
          f"import file renamed to {os.path.basename(target)}",
          flush=True)
    return imported


# ---------------------------------------------------------------- handler
class Handler(BaseHTTPRequestHandler):
    # ADMS is confined to these exact paths (fix 39).
    ICLOCK_PATHS = ("/iclock/cdata", "/iclock/getrequest",
                    "/iclock/devicecmd")

    def log_message(self, fmt, *args):
        log_raw(f"{self.client_address[0]} {fmt % args}")

    def reply(self, code, body, ctype="text/plain; charset=utf-8",
              filename=None, extra_headers=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control",
                         "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Pragma", "no-cache")
        self.send_header("Expires", "0")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'unsafe-inline'; "
            "style-src 'self' 'unsafe-inline' "
            "https://fonts.googleapis.com; "
            "font-src 'self' https://fonts.gstatic.com data:; "
            "img-src 'self' data: blob:; connect-src 'self'; "
            "object-src 'none'; base-uri 'none'; "
            "frame-ancestors 'none'; form-action 'self'")
        if filename:
            self.send_header("Content-Disposition",
                             f'attachment; filename="{filename}"')
        for k, v in (extra_headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def reply_json(self, code, obj, extra_headers=None):
        self.reply(code, json.dumps(obj, ensure_ascii=False),
                   "application/json; charset=utf-8",
                   extra_headers=extra_headers)

    def _is_iclock(self, path):
        return path.rstrip("/") in self.ICLOCK_PATHS

    def _is_localhost(self):
        ip = self.client_address[0] if self.client_address else ""
        return ip in ("127.0.0.1", "::1", "::ffff:127.0.0.1")

    def _authorized(self, state):
        """Password set -> valid session. No password yet -> the data
        is only open on the gym PC itself (localhost); from the
        network nothing opens until a password exists (1.2.15)."""
        if not password_is_set(state):
            return self._is_localhost()
        return valid_session(self.headers.get("Cookie"), state)

    def _origin_ok(self):
        """Mutating non-ADMS requests: a present Origin must match
        Host, else 403 (fix 37)."""
        origin = self.headers.get("Origin")
        if not origin:
            return True
        host = (self.headers.get("Host") or "").strip().lower()
        netloc = urlparse(origin).netloc.strip().lower()
        return bool(netloc) and netloc == host

    def do_GET(self):
        global LAST_DEVICE_SEEN
        u = urlparse(self.path)
        q = parse_qs(u.query)
        if SITES_PAUSED and not self._is_iclock(u.path):
            return self.reply(404, "not found\n")
        state = load_state()
        authed = self._authorized(state)
        if u.path in ("/employee", "/employee/"):
            try:
                return self.reply(200, dashboard_html(locked=True),
                                  "text/html; charset=utf-8")
            except OSError:
                return self.reply(500, "dashboard.html is missing next to server.py\n")
        if u.path == "/api/employee/data":
            emp_name = employee_session_name(
                self.headers.get("Cookie"), state)
            if not emp_name:
                return self.reply_json(401, {"ok": False,
                                             "error": "employee locked"})
            if employee_must_change(state, emp_name):
                return self.reply_json(403, {"ok": False,
                                             "error": "must change password",
                                             "mustChange": True,
                                             "name": emp_name})
            return self.reply_json(200, employee_api_data(emp_name))
        if u.path.startswith("/photos/") and not authed:
            emp_name = employee_session_name(
                self.headers.get("Cookie"), state)
            pin = u.path.rsplit("/", 1)[-1]
            users = load_users()
            if emp_name:  # لوحة الشرف: صور الزملاء باينة للموظفين
                path = photo_path(pin)
                if path:
                    ctype = {"jpg": "image/jpeg", "png": "image/png",
                             "webp": "image/webp"}[path.rsplit(".", 1)[-1]]
                    with open(path, "rb") as f:
                        return self.reply(200, f.read(), ctype)
            return self.reply(404, "no photo\n")
        if u.path in ("/", "/index.html"):
            try:
                # Locked: dashboard shell with empty boot + pwSet so
                # it can show the lock screen, but no data (fix 35).
                return self.reply(
                    200, dashboard_html(
                        locked=not authed,
                        setup_required=(not authed
                                        and not password_is_set(state))),
                    "text/html; charset=utf-8")
            except OSError:
                return self.reply(500, "dashboard.html is missing next to server.py\n")
        if self._is_iclock(u.path):
            LAST_DEVICE_SEEN = datetime.now()
            log_raw(f"GET {self.path}")
            if u.path.rstrip("/") == "/iclock/cdata":
                sn = (q.get("SN") or [""])[0]
                body = (
                    f"GET OPTION FROM: {sn}\n"
                    "ATTLOGStamp=9999\nOPERLOGStamp=9999\nATTPHOTOStamp=9999\n"
                    "ErrorDelay=30\nDelay=10\nTransTimes=00:00;14:05\n"
                    "TransInterval=1\nTransFlag=1111000000\nTimeZone=2\n"
                    "Realtime=1\nEncrypt=None\n"
                )
                return self.reply(200, body)
            return self.reply(200, "OK\n")
        if u.path.startswith("/iclock"):
            return self.reply(404, "not found\n")
        if not authed:
            return self.reply_json(
                401, {"ok": False, "error": "locked",
                      "pwSet": password_is_set(state),
                      "setupRequired": not password_is_set(state)})
        if u.path == "/api/offline.html":
            try:
                stamp = datetime.now().strftime("%Y-%m-%d-%H%M")
                return self.reply(200, offline_snapshot_html(),
                                  "text/html; charset=utf-8",
                                  f"FHG-Attendence-{stamp}.html")
            except OSError:
                return self.reply(500, "dashboard.html is missing next to server.py\n")
        if u.path == "/api/data":
            return self.reply_json(200, api_data())
        if u.path == "/api/backup.zip":
            try:
                date, payload = latest_backup_zip()
            except OSError as exc:
                return self.reply_json(500, {"ok": False, "error": str(exc)})
            return self.reply(200, payload, "application/zip",
                              f"gym-backup-{date}.zip")
        if u.path.startswith("/photos/"):
            pin = u.path.rsplit("/", 1)[-1]
            path = photo_path(pin)
            if not path:
                return self.reply(404, "no photo\n")
            ctype = {"jpg": "image/jpeg", "png": "image/png",
                     "webp": "image/webp"}[path.rsplit(".", 1)[-1]]
            with open(path, "rb") as f:
                return self.reply(200, f.read(), ctype)
        if u.path == "/api/raw.csv":
            if os.path.exists(ATT_CSV):
                with open(ATT_CSV, "rb") as f:
                    return self.reply(200, f.read(),
                                      "text/csv; charset=utf-8",
                                      "attendance-raw.csv")
            return self.reply(404, "no attendance.csv yet\n")
        return self.reply(404, "not found\n")

    def do_POST(self):
        global LAST_DEVICE_SEEN
        u = urlparse(self.path)
        q = parse_qs(u.query)
        is_iclock = self._is_iclock(u.path)
        # Body size / Content-Length sanity (fix 29): a bogus or
        # oversized length gets a clean 400/413, never a hung socket.
        raw_length = self.headers.get("Content-Length")
        try:
            length = int(raw_length) if raw_length is not None else 0
            if length < 0:
                raise ValueError
        except ValueError:
            self.close_connection = True
            return self.reply_json(400, {"ok": False,
                                         "error": "bad Content-Length"})
        limit = (BODY_LIMIT_ICLOCK if is_iclock
                 else BODY_LIMITS.get(u.path, BODY_LIMIT_DEFAULT))
        if length > limit:
            self.close_connection = True
            return self.reply_json(413, {"ok": False,
                                         "error": "body too large"})
        raw = self.rfile.read(length) if length else b""
        text = raw.decode("utf-8", errors="replace")
        ip = self.client_address[0]

        if SITES_PAUSED and not is_iclock:
            return self.reply(404, "not found\n")
        if not is_iclock and not self._origin_ok():
            return self.reply_json(403, {"ok": False,
                                         "error": "origin mismatch"})

        # Password endpoint is the login path: reachable while locked,
        # but verify/current checks are rate-limited per IP.
        if u.path == "/api/password":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            if not isinstance(payload, dict):
                return self.reply_json(400, {"ok": False,
                                             "error": "payload must be an object"})
            action = str(payload.get("action") or "")
            state = load_state()
            if action == "logout":
                revoke_session(self.headers.get("Cookie"))
                return self.reply_json(
                    200, {"ok": True, "pwSet": password_is_set(state)},
                    {"Set-Cookie": session_cookie_header(None)})
            pw_key = "manager:" + ip
            if action == "verify":
                locked_for = pw_attempt_start(pw_key) \
                    if password_is_set(state) else 0
                if locked_for:
                    return self.reply_json(
                        429, {"ok": False, "error": "محاولات كتير، استنى شوية وحاول تاني",
                              "retryAfter": locked_for,
                              "pwSet": password_is_set(state)},
                        {"Retry-After": str(locked_for)})
                valid = verify_password(payload.get("password"), state)
                headers = {}
                if valid:
                    pw_record_success(pw_key)
                    headers["Set-Cookie"] = session_cookie_header(
                        make_session_cookie(state))
                elif password_is_set(state):
                    pw_record_failure(pw_key)
                return self.reply_json(200, {
                    "ok": True, "pwSet": password_is_set(state),
                    "valid": valid}, headers)
            if action in ("set", "remove"):
                # First-ever password setup only from the gym PC itself.
                if not password_is_set(state) and not self._is_localhost():
                    return self.reply_json(403, {
                        "ok": False, "setupRequired": True,
                        "error": "حط الباسورد الأول من كمبيوتر الجيم نفسه"})
                locked_for = pw_attempt_start(pw_key) \
                    if password_is_set(state) else 0
                if locked_for:
                    return self.reply_json(
                        429, {"ok": False, "error": "محاولات كتير، استنى شوية وحاول تاني",
                              "retryAfter": locked_for,
                              "pwSet": password_is_set(state)},
                        {"Retry-After": str(locked_for)})
                if password_is_set(state) and not verify_password(
                        payload.get("current"), state):
                    pw_record_failure(pw_key)
                    return self.reply_json(403, {"ok": False,
                                                 "error": "current password wrong",
                                                 "pwSet": True})
                pw_record_success(pw_key)
                if action == "remove":
                    set_password_record(None)
                    return self.reply_json(
                        200, {"ok": True, "pwSet": False},
                        {"Set-Cookie": session_cookie_header(None)})
                new_pw = str(payload.get("password") or "")
                if len(new_pw) < 4:
                    return self.reply_json(400, {"ok": False,
                                                 "error": "password too short",
                                                 "pwSet": password_is_set(state)})
                new_state = set_password_record(hash_password(new_pw))
                return self.reply_json(
                    200, {"ok": True, "pwSet": True,
                          "stateVersion": new_state["stateVersion"]},
                    {"Set-Cookie": session_cookie_header(
                        make_session_cookie(new_state))})
            return self.reply_json(400, {"ok": False, "error": "bad action"})

        if is_iclock:
            LAST_DEVICE_SEEN = datetime.now()
            table = (q.get("table") or [""])[0].upper()
            log_raw(f"POST {self.path}\n{redact_removed(text)}")
            lines = [ln for ln in text.splitlines() if ln.strip()]
            if u.path.rstrip("/") != "/iclock/cdata":
                return self.reply(200, "OK\n")
            if table == "ATTLOG":
                n = save_attendance(lines)
                print(f"ATTLOG received: {len(lines)} lines, {n} new")
                return self.reply(200, f"OK: {len(lines)}\n")
            if table in ("OPERLOG", "USER", "USERINFO"):
                n = parse_operlog(lines)
                print(f"OPERLOG received: {len(lines)} lines, {n} users")
                return self.reply(200, f"OK: {len(lines)}\n")
            print(f"POST table={table or '?'}: {len(lines)} lines (logged only)")
            return self.reply(200, f"OK: {len(lines)}\n")
        if u.path.startswith("/iclock"):
            return self.reply(404, "not found\n")


        # Employee portal endpoints: own session, never manager data.
        if u.path.startswith("/api/employee/"):
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            if not isinstance(payload, dict):
                return self.reply_json(400, {"ok": False,
                                             "error": "payload must be an object"})
            state = load_state()
            if u.path == "/api/employee/login":
                emp_key = ("emp:" + normalize_phone(payload.get("phone"))
                           + ":" + ip)
                locked_for = pw_attempt_start(emp_key)
                if locked_for:
                    return self.reply_json(
                        429, {"ok": False, "error": "محاولات كتير، استنى شوية وحاول تاني",
                              "retryAfter": locked_for},
                        {"Retry-After": str(locked_for)})
                name = employee_by_phone(state, payload.get("phone"))
                if not name or not verify_employee_password(
                        state, name, payload.get("password")):
                    pw_record_failure(emp_key)
                    return self.reply_json(401, {
                        "ok": False,
                        "error": "رقم التليفون أو الباسورد غلط"})
                pw_record_success(emp_key)
                return self.reply_json(200, {
                    "ok": True, "name": name,
                    "mustChange": employee_must_change(state, name)},
                    {"Set-Cookie": employee_cookie_header(
                        make_employee_cookie(state, name))})
            emp_name = employee_session_name(
                self.headers.get("Cookie"), state)
            if u.path == "/api/employee/logout":
                revoke_session(self.headers.get("Cookie"),
                               employee=True)
                return self.reply_json(
                    200, {"ok": True},
                    {"Set-Cookie": employee_cookie_header(None)})
            if not emp_name:
                return self.reply_json(401, {"ok": False,
                                             "error": "employee locked"})
            if u.path == "/api/employee/change-password":
                if not employee_must_change(state, emp_name):
                    ch_key = "emp-change:" + emp_name + ":" + ip
                    locked_for = pw_attempt_start(ch_key)
                    if locked_for:
                        return self.reply_json(429, {
                            "ok": False, "error": "محاولات كتير، استنى شوية وحاول تاني",
                            "retryAfter": locked_for},
                            {"Retry-After": str(locked_for)})
                    if not verify_employee_password(
                            state, emp_name, payload.get("current")):
                        pw_record_failure(ch_key)
                        return self.reply_json(403, {
                            "ok": False,
                            "error": "اكتب باسوردك الحالي صح الأول"})
                    pw_record_success(ch_key)
                new_pw = str(payload.get("password") or "")
                confirm = str(payload.get("confirm") or "")
                if new_pw != confirm:
                    return self.reply_json(400, {
                        "ok": False, "error": "الباسوردين مش زي بعض"})
                if len(new_pw) < 4:
                    return self.reply_json(400, {
                        "ok": False,
                        "error": "الباسورد قصير — 4 حروف أو أرقام على الأقل"})
                if new_pw == "123":
                    return self.reply_json(400, {
                        "ok": False,
                        "error": "ما ينفعش الباسورد الجديد يبقى 123"})
                with LOCK:
                    fresh = load_state()
                    rec = hash_password(new_pw)
                    rec["mustChange"] = False
                    fresh.setdefault("employeePasswords", {})[emp_name] = rec
                    add_notification(fresh, emp_name, emp_name,
                                     "password", "غيّرت باسوردك بنجاح")
                    fresh = write_state(fresh)
                # New cookie bound to the new password version; every
                # older session of this employee is now dead.
                return self.reply_json(
                    200, {"ok": True, "name": emp_name,
                          "mustChange": False},
                    {"Set-Cookie": employee_cookie_header(
                        make_employee_cookie(fresh, emp_name))})
            if employee_must_change(state, emp_name):
                return self.reply_json(403, {"ok": False,
                                             "error": "must change password",
                                             "mustChange": True})
            if u.path == "/api/employee/record":
                kind = str(payload.get("type") or "").strip().lower()
                date = _valid_date(payload.get("date"))
                if kind not in EMP_RECORD_TYPES or not date:
                    return self.reply_json(400, {
                        "ok": False, "error": "نوع التسجيل أو التاريخ غلط"})
                _day = datetime.strptime(date, "%Y-%m-%d").date()
                _today = datetime.now().date()
                if _day > _today + timedelta(days=366) or \
                        _day < _today - timedelta(days=5 * 366):
                    return self.reply_json(400, {
                        "ok": False,
                        "error": "التاريخ ده مش معقول — اختار تاريخ قريب"})
                amount = None
                days = None
                if kind == "advance":
                    amount = _clean_money(payload.get("amount"), None,
                                          False)
                    if amount is None:
                        return self.reply_json(400, {
                            "ok": False, "error": "المبلغ لازم يبقى أكبر من صفر"})
                    if float(amount) > 100000:
                        return self.reply_json(400, {
                            "ok": False,
                            "error": "المبلغ أكبر من الحد المسموح (100000 جنيه) — كلّم المدير"})
                elif kind == "water":
                    amount = "20"
                else:
                    # مكافأة/خصم بعدد أيام: السعر تلقائي
                    # من المرتب (المرتب ÷ 30) ومش من إدخال الموظف.
                    salary = 0.0
                    try:
                        salary = float((state.get("salaries") or {})
                                       .get(emp_name) or 0)
                    except (TypeError, ValueError):
                        salary = 0.0
                    if salary <= 0:
                        return self.reply_json(400, {
                            "ok": False,
                            "error": "المدير لسه ما حطش مرتبك — كلّمه الأول"})
                    daily = salary / 30.0
                    try:
                        days = int(payload.get("days") or 1)
                    except (TypeError, ValueError):
                        days = 1
                    days = max(1, min(4, days))
                    value = daily * days
                    amount = ("%.2f" % value).rstrip("0").rstrip(".")
                note = str(payload.get("note") or "")[:200]
                client_id = str(payload.get("clientId") or "")[:80]
                with LOCK:
                    fresh = load_state()
                    if client_id:
                        for _r in fresh.get("selfRecords", []):
                            if _r.get("name") == emp_name and \
                                    _r.get("clientId") == client_id:
                                return self.reply_json(200, {
                                    "ok": True, "record": _r,
                                    "duplicate": True})
                    if any(_r.get("name") == emp_name
                           and _r.get("type") == kind
                           and _r.get("date") == date
                           and _r.get("status", "approved") != "rejected"
                           for _r in fresh.get("selfRecords", [])):
                        return self.reply_json(409, {
                            "ok": False,
                            "error": "انت مسجّل نفس النوع في نفس اليوم قبل كده — ما اتكررش"})
                    record = {"id": "self-" + secrets.token_hex(8),
                              "name": emp_name, "type": kind,
                              "amount": amount, "date": date, "note": note,
                              "days": days,
                              "status": "pending",
                              "clientId": client_id,
                              "createdAt": datetime.now().isoformat(
                                  timespec="seconds")}
                    fresh.setdefault("selfRecords", []).append(record)
                    label = SELF_RECORD_LABELS[kind]
                    detail = (f" {amount} جنيه" if amount else "")
                    add_notification(
                        fresh, "manager", emp_name, "self-record-pending",
                        f"{emp_name} طالب {label}{detail} بتاريخ {date} "
                        f"— مستني موافقتك، ولسه ما اتحسبش على المرتب"
                        + (f" — {note}" if note else ""))
                    add_notification(
                        fresh, emp_name, emp_name, "self-record-pending",
                        f"طلبك {label}{detail} بتاريخ {date} مستني "
                        f"موافقة المدير — لسه ما اتحسبش على مرتبك"
                        + (f" — {note}" if note else ""))
                    write_state(fresh)
                return self.reply_json(200, {"ok": True, "record": record})
            if u.path == "/api/employee/instapay":
                method = str(payload.get("method") or "instapay")
                link = str(payload.get("link") or "").strip()
                wallet = "".join(ch for ch in str(
                    payload.get("wallet") or "") if ch.isdigit())
                if method not in ("instapay", "wallet"):
                    return self.reply_json(400, {"ok": False,
                        "error": "طريقة قبض مش معروفة"})
                if (method == "wallet" and not wallet) or (
                        method == "instapay" and not link):
                    return self.reply_json(400, {"ok": False, "error":
                        "اكتب اللينك أو رقم المحفظة الأول"})
                if method == "wallet" and wallet and not (
                        len(wallet) == 11 and wallet.startswith("01")):
                    return self.reply_json(400, {"ok": False, "error":
                        "رقم المحفظة لازم يبقى 11 رقم ويبدأ بـ01"})
                if method == "instapay" and link and not link.startswith("https://ipn.eg/"):
                    return self.reply_json(400, {"ok": False, "error":
                        "اللينك لازم يبدأ بـ https://ipn.eg/ — انسخه "
                        "من تطبيق إنستا باي"})
                with LOCK:
                    fresh = load_state()
                    prof = fresh.setdefault("profiles", {}).setdefault(
                        emp_name, {})
                    prof["payMethod"] = method
                    if method == "instapay":
                        prof["instapayLink"] = link
                    else:
                        prof["walletNumber"] = wallet
                    if link or wallet:
                        add_notification(
                            fresh, "manager", emp_name, "instapay-link",
                            f"{emp_name} حط طريقة قبض مرتبه — "
                            "هيظهر جنب التفاصيل في حساب الفلوس")
                    write_state(fresh)
                return self.reply_json(200, {"ok": True})
            if u.path == "/api/employee/record-delete":
                rid = str(payload.get("id") or "")
                with LOCK:
                    fresh = load_state()
                    mine = [r for r in fresh.get("selfRecords", [])
                            if r.get("id") == rid
                            and r.get("name") == emp_name]
                    if not mine:
                        return self.reply_json(404, {
                            "ok": False, "error": "التسجيل ده مش بتاعك"})
                    record = mine[0]
                    if record.get("status", "pending") != "pending":
                        return self.reply_json(403, {
                            "ok": False,
                            "error": "التسجيل المعتمد المدير بس اللي يقدر يمسحه"})
                    fresh["selfRecords"] = [
                        r for r in fresh["selfRecords"]
                        if r.get("id") != rid]
                    label = SELF_RECORD_LABELS.get(record["type"],
                                                   record["type"])
                    add_notification(
                        fresh, "manager", emp_name, "self-record-delete",
                        f"{emp_name} مسح تسجيل {label} بتاريخ "
                        f"{record['date']}")
                    add_notification(
                        fresh, emp_name, emp_name, "self-record-delete",
                        f"مسحت تسجيل {label} بتاريخ {record['date']}")
                    write_state(fresh)
                return self.reply_json(200, {"ok": True})
            if u.path == "/api/employee/photo":
                users = load_users()
                pin = next((p for p, n in users.items()
                            if n == emp_name), "")
                if not pin:
                    return self.reply_json(404, {"ok": False,
                                                 "error": "no employee"})
                try:
                    url = save_photo(pin, str(payload.get("data") or ""))
                except (ValueError, OSError) as exc:
                    return self.reply_json(400, {"ok": False,
                                                 "error": str(exc)})
                return self.reply_json(200, {"ok": True, "photo": url})
            if u.path == "/api/employee/notifications/read":
                with LOCK:
                    fresh = load_state()
                    for n in fresh.get("notifications", []):
                        if n.get("to") == emp_name:
                            n["read"] = True
                    _users = load_users()
                    _mine = sorted(
                        [q for q in (apply_overrides(
                            load_punches(_users), fresh)
                            + manual_punches(fresh))
                         if q["name"] == emp_name],
                        key=lambda q: q["dt"])
                    _read = fresh.setdefault(
                        "systemNotificationRead", {}).setdefault(
                            emp_name, [])
                    for _n in employee_system_notifications(
                            emp_name, _mine, fresh):
                        if _n["id"] not in _read:
                            _read.append(_n["id"])
                    write_state(fresh)
                return self.reply_json(200, {"ok": True})
            return self.reply_json(404, {"ok": False, "error": "not found"})

        # Everything else needs a session when a password is set.
        state = load_state()
        if not self._authorized(state):
            return self.reply_json(
                401, {"ok": False, "error": "locked",
                      "pwSet": password_is_set(state),
                      "setupRequired": not password_is_set(state)})

        if u.path == "/api/state":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            if not isinstance(payload, dict):
                return self.reply_json(400, {"ok": False,
                                             "error": "payload must be an object"})
            try:
                saved = save_state(payload)
            except StateConflict as exc:
                return self.reply_json(409, {
                    "ok": False, "error": "state version conflict",
                    "stateVersion": exc.current})
            except (ValueError, OSError, KeyError, TypeError,
                    AttributeError) as exc:
                return self.reply_json(400, {"ok": False, "error": str(exc)})
            return self.reply_json(200, {
                "ok": True, "manual": len(saved["manual"]),
                "stateVersion": saved["stateVersion"]})

        if u.path == "/api/employee-password-reset":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            name = str((payload or {}).get("name") or "").strip()
            if name not in set(load_users().values()):
                return self.reply_json(404, {"ok": False,
                                             "error": "موظف مش موجود"})
            with LOCK:
                fresh = load_state()
                rec = hash_password("123")
                rec["mustChange"] = True
                fresh.setdefault("employeePasswords", {})[name] = rec
                add_notification(
                    fresh, name, name, "password-reset",
                    "المدير صفّر باسوردك لـ123 — ادخل بيه واعمل باسورد جديد")
                write_state(fresh)
            return self.reply_json(200, {"ok": True, "name": name})
        if u.path == "/api/self-record-delete":
            # Manager removes any self-record an employee made for
            # himself; its salary/balance effect reverses at once and
            # the employee is notified in his inbox.
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False,
                                             "error": "bad json"})
            rid = str((payload or {}).get("id") or "")
            with LOCK:
                fresh = load_state()
                found = [r for r in fresh.get("selfRecords", [])
                         if r.get("id") == rid]
                if not found:
                    return self.reply_json(404, {
                        "ok": False, "error": "التسجيل مش موجود"})
                record = found[0]
                fresh["selfRecords"] = [
                    r for r in fresh["selfRecords"]
                    if r.get("id") != rid]
                label = SELF_RECORD_LABELS.get(record["type"],
                                               record["type"])
                add_notification(
                    fresh, record["name"], record["name"],
                    "self-record-delete",
                    f"المدير شال تسجيل {label} اللي سجلته بنفسك "
                    f"بتاريخ {record['date']}")
                write_state(fresh)
            return self.reply_json(200, {"ok": True})
        if u.path == "/api/self-record-decide":
            # Manager approves/rejects a pending employee self-record
            # (1.2.32). Only an approval lets it touch salary/leave;
            # the employee is notified either way.
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False,
                                             "error": "bad json"})
            rid = str((payload or {}).get("id") or "")
            decision = str((payload or {}).get("decision") or "")
            if decision not in ("approve", "reject"):
                return self.reply_json(400, {"ok": False,
                                             "error": "قرار غلط"})
            with LOCK:
                fresh = load_state()
                found = [r for r in fresh.get("selfRecords", [])
                         if r.get("id") == rid]
                if not found:
                    return self.reply_json(404, {
                        "ok": False, "error": "التسجيل مش موجود"})
                record = found[0]
                if record.get("status", "approved") != "pending":
                    return self.reply_json(409, {
                        "ok": False,
                        "error": "الطلب ده اتقرر فيه قبل كده"})
                record["status"] = ("approved" if decision == "approve"
                                    else "rejected")
                record["decidedAt"] = datetime.now().isoformat(
                    timespec="seconds")
                label = SELF_RECORD_LABELS.get(record["type"],
                                               record["type"])
                amount = record.get("amount")
                detail = (f" {amount} جنيه" if amount else "")
                add_notification(
                    fresh, record["name"], record["name"],
                    "self-record-decision",
                    (f"المدير وافق على طلبك {label}{detail} بتاريخ "
                     f"{record['date']} — اتحسب على مرتبك"
                     if decision == "approve" else
                     f"المدير رفض طلبك {label}{detail} بتاريخ "
                     f"{record['date']} — ما اتحسبش على مرتبك"))
                write_state(fresh)
            return self.reply_json(200, {"ok": True,
                                         "status": record["status"]})
        if u.path == "/api/notifications/read":
            with LOCK:
                fresh = load_state()
                for n in fresh.get("notifications", []):
                    if n.get("to") == "manager":
                        n["read"] = True
                write_state(fresh)
            return self.reply_json(200, {"ok": True})
        if u.path == "/api/update-check":
            info = check_for_update(manual=True)
            return self.reply_json(200, {"ok": info["status"] != "error",
                                         "update": info})

        if u.path == "/api/backup":
            try:
                date, created = make_backup(force=True)
            except OSError as exc:
                return self.reply_json(500, {"ok": False, "error": str(exc)})
            return self.reply_json(200, {"ok": True, "date": date,
                                         "created": created,
                                         **backup_info()})
        if u.path == "/api/import-backup":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False,
                                             "error": "bad json"})
            try:
                saved = import_backup(payload)
            except (ValueError, OSError) as exc:
                return self.reply_json(400, {"ok": False,
                                             "error": str(exc)})
            return self.reply_json(200, {
                "ok": True, "manual": len(saved["manual"]),
                "stateVersion": saved["stateVersion"]})
        if u.path == "/api/photo":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            if not isinstance(payload, dict):
                return self.reply_json(400, {"ok": False,
                                             "error": "payload must be an object"})
            try:
                url = save_photo(str(payload.get("pin") or ""),
                                 str(payload.get("data") or ""))
            except (ValueError, OSError) as exc:
                return self.reply_json(400, {"ok": False, "error": str(exc)})
            return self.reply_json(200, {"ok": True, "photo": url})

        # Punch posts (or anything else) to a non-ADMS path: 404.
        return self.reply(404, "not found\n")


class Server(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True


if __name__ == "__main__":
    if os.environ.get("FHG_SELFTEST") == "1":
        print(f"FHG Attendence {APP_VERSION} self-test ok")
        raise SystemExit(0)
    purge_removed()
    merge_import()
    try:
        if load_state().get("backup", True):
            make_backup()
    except Exception as exc:
        print(f"Startup backup failed: {exc}", flush=True)
    threading.Thread(target=backup_loop, daemon=True).start()
    if not UPDATE_DISABLED:
        threading.Thread(target=update_loop, daemon=True).start()
    print(f"Gym attendance server running on port {PORT}")
    print(f"Dashboard on this laptop: http://127.0.0.1:{PORT}/")
    print("From the phone on gym Wi-Fi / Tailscale: http://<laptop-ip>:8082/")
    print("Leave this window open. Press Ctrl+C to stop.")
    Server(("0.0.0.0", PORT), Handler).serve_forever()

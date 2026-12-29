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
import subprocess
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
PORT = 8082

# ---------------------------------------------------------- auto-update
# Code-only updates from the public GitHub repo. The updater downloads
# version.json, and when it names a newer version it downloads ONLY
# server.py + dashboard.html, verifies size + sha256 + Python compile +
# a self-test run, backs the old code up in code-backups/, replaces the
# two code files and restarts itself. It never touches attendance.csv,
# state.json, users.csv, photos/ or backups/.
APP_VERSION = "1.2.4"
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
               "status": "idle", "availableVersion": None, "error": None}
UPDATE_LOCK = threading.Lock()
_UPDATE_LAST_LOGGED = [None]

# Employees removed for good (left the gym). Their punches are purged
# from local files on startup and future terminal records for these
# pins/names are ignored, so they never reappear in the dashboard.
REMOVED_PINS = {"2", "7"}   # Hassan, Jana
REMOVED_NAMES = {"hassan", "jana"}


def is_removed(pin="", name=""):
    return (str(pin).strip() in REMOVED_PINS
            or str(name).strip().lower() in REMOVED_NAMES)

LOCK = threading.Lock()
LAST_DEVICE_SEEN = None

DEFAULT_STATE = {
    "manual": [],          # [{id, name, dt (ISO), note}]
    "rest": {"Malak.Ehab": [3, 4]},  # {name: [weekdays 0=Sunday..6]} Wed+Thu
    "holidays": [],        # [{date (ISO), name}]
    "grace": 10,
    "dupIgnore": True,
    "dupMinutes": 5,
    "backup": True,
    "backupFreq": "يوميًا",
    "homeAccess": False,
    "moneyRate": "50",
    "moneyMult": "1.5",
    "leaves": [{"id": "malak-permission-2026-12-19", "name": "Malak.Ehab",
                "date": "2026-12-19", "note": "إذن امتحان"}],
                           # [{id, name, date (YYYY-MM-DD), note}] approved leave
    "profiles": {},        # {employee name: {phone, notes, vacationAllowance}}
    "overrides": [],       # [{key, pin, origDt, status, newDt, deleted, note}]
                           # edits/deletes of device punches, keyed by
                           # pin+original datetime+status so a device
                           # re-send never resurrects/overwrites them
    "notifyEnabled": False,
    "notifySound": True,
    "password": None,      # {salt, hash} pbkdf2 record, never plaintext,
                           # never sent to the dashboard (see api_data)
}


def log_raw(text):
    try:
        with LOCK:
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
                pin = (row.get("pin") or "").strip()
                name = (row.get("name") or "").strip()
                if pin and not is_removed(pin, name):
                    users[pin] = name or pin
    return users


def save_user(pin, name):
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
    if os.path.exists(ATT_CSV):
        with open(ATT_CSV, newline="", encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                keys.add(((row.get("pin") or "").strip(),
                          (row.get("datetime") or "").strip(),
                          (row.get("status") or "").strip()))
    return keys


def save_attendance(lines):
    """Append new ATTLOG punches to attendance.csv. Duplicates
    (pin+datetime+status) skip, and punches from removed employees
    (pins 2 and 7) are ignored and never stored."""
    with LOCK:
        keys = existing_keys()
        new_rows = []
        for line in lines:
            parts = line.strip().split("\t")
            if len(parts) < 2 or not parts[0].strip():
                continue
            pin = parts[0].strip()
            if is_removed(pin):
                continue
            when = parts[1].strip()
            status = parts[2].strip() if len(parts) > 2 else ""
            verify = parts[3].strip() if len(parts) > 3 else ""
            key = (pin, when, status)
            if key in keys:
                continue
            keys.add(key)
            new_rows.append([pin, when, status, verify, line.strip()])
        if new_rows:
            exists = os.path.exists(ATT_CSV)
            with open(ATT_CSV, "a", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f)
                if not exists:
                    w.writerow(["pin", "datetime", "status", "verify", "raw"])
                w.writerows(new_rows)
        return len(new_rows)


def parse_operlog(lines):
    count = 0
    for line in lines:
        if "PIN=" not in line:
            continue
        fields = {}
        for chunk in line.replace("\t", " ").split():
            if "=" in chunk:
                k, v = chunk.split("=", 1)
                fields[k.strip().lower()] = v.strip()
        pin = fields.get("pin", "")
        name = fields.get("name", "")
        if pin and name and not is_removed(pin, name):
            save_user(pin, name)
            count += 1
    return count


def load_punches(users):
    punches = []
    if os.path.exists(ATT_CSV):
        with open(ATT_CSV, newline="", encoding="utf-8-sig") as f:
            for r in csv.DictReader(f):
                pin = (r.get("pin") or "").strip()
                if is_removed(pin, users.get(pin, "")):
                    continue
                when = (r.get("datetime") or "").strip()
                try:
                    datetime.strptime(when, "%Y-%m-%d %H:%M:%S")
                except ValueError:
                    continue
                status = (r.get("status") or "").strip()
                punches.append({
                    "id": f"dev-{pin}-{when}-{status}",
                    "key": f"{pin}|{when}|{status}",
                    "name": users.get(pin, pin),
                    "pin": pin,
                    "dt": when,
                    "origDt": when,
                    "status": status,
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
    """Malak's weekly rest is Wednesday+Thursday. Merge both days into
    any older saved setting (e.g. Thursday only) without dropping any
    other saved rest day or touching the rest of state."""
    rest = clean_rest_map(rest)
    rest["Malak.Ehab"] = normalize_rest(rest.get("Malak.Ehab", []) + [3, 4])
    return rest


MALAK_PERMISSION = {"id": "malak-permission-2026-12-19",
                    "name": "Malak.Ehab", "date": "2026-12-19",
                    "note": "إذن امتحان"}


def ensure_malak_permission(leaves):
    """Malak had إذن امتحان on Sat 2026-12-19: not an absence.
    Merge exactly one such entry into any saved/incoming leaves so
    migration is idempotent and a dashboard save can never erase it,
    without touching other leaves/state."""
    out = []
    for x in leaves if isinstance(leaves, list) else []:
        if not isinstance(x, dict) or is_removed(name=x.get("name", "")):
            continue
        if (str(x.get("name") or "") == MALAK_PERMISSION["name"]
                and str(x.get("date") or "")[:10] == MALAK_PERMISSION["date"]):
            continue  # replaced by the canonical entry below
        out.append(x)
    out.append(dict(MALAK_PERMISSION))
    return out


def load_state():
    state = dict(DEFAULT_STATE)
    state["rest"] = clean_rest_map(DEFAULT_STATE["rest"])
    state["leaves"] = ensure_malak_permission(DEFAULT_STATE["leaves"])
    if os.path.exists(STATE_JSON):
        try:
            with open(STATE_JSON, encoding="utf-8") as f:
                saved = json.load(f)
            if isinstance(saved, dict):
                state.update({k: saved[k] for k in DEFAULT_STATE if k in saved})
            state["manual"] = [m for m in state.get("manual", [])
                               if isinstance(m, dict)
                               and not is_removed(name=m.get("name", ""))]
            # Migration: force-merge Malak's Wed+Thu rest into older
            # saved state too (a saved Thursday-only entry previously
            # made Wednesday count as absence).
            state["rest"] = enforce_malak_rest(state.get("rest"))
            state["leaves"] = ensure_malak_permission(state.get("leaves"))
            if isinstance(state.get("profiles"), dict):
                state["profiles"] = {k: v for k, v in state["profiles"].items()
                                     if not is_removed(name=k)}
            if isinstance(state.get("overrides"), list):
                state["overrides"] = [o for o in state["overrides"]
                                      if isinstance(o, dict)
                                      and not is_removed(o.get("pin", ""))]
            else:
                state["overrides"] = []
            pw = state.get("password")
            if not (isinstance(pw, dict) and pw.get("salt") and pw.get("hash")):
                state["password"] = None
        except (OSError, ValueError):
            pass
    return state


def write_state(state):
    tmp = STATE_JSON + ".tmp"
    with LOCK:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, indent=1)
        os.replace(tmp, STATE_JSON)
    return state


def save_state(incoming):
    if not isinstance(incoming, dict):
        raise ValueError("state must be an object")
    state = dict(DEFAULT_STATE)
    state["rest"] = clean_rest_map(DEFAULT_STATE["rest"])
    state["leaves"] = ensure_malak_permission(DEFAULT_STATE["leaves"])
    for key in DEFAULT_STATE:
        if key in incoming:
            state[key] = incoming[key]
    # The dashboard never sends the password record; a normal settings
    # save must not wipe a password set via /api/password.
    if "password" not in incoming:
        state["password"] = load_state().get("password")
    # Light validation so a bad payload cannot corrupt the file.
    if not isinstance(state["manual"], list):
        state["manual"] = []
    state["manual"] = [
        {"id": str(m.get("id") or f"m-{i}"), "name": str(m.get("name") or ""),
         "dt": str(m.get("dt") or ""), "note": str(m.get("note") or "")}
        for i, m in enumerate(state["manual"])
        if isinstance(m, dict) and m.get("name") and m.get("dt")
        and not is_removed(name=m.get("name", ""))
    ]
    existing_rest = load_state().get("rest", {})
    if "rest" not in incoming:
        state["rest"] = existing_rest
    else:
        cleaned = clean_rest_map(state.get("rest"))
        # Partial payloads must not wipe rest days they did not mention;
        # an explicit [] from the UI still clears that employee.
        for name, days in existing_rest.items():
            cleaned.setdefault(name, days)
        state["rest"] = cleaned
    state["rest"] = enforce_malak_rest(state.get("rest"))
    if not isinstance(state["holidays"], list):
        state["holidays"] = []
    if not isinstance(state["leaves"], list):
        state["leaves"] = []
    state["leaves"] = [
        {"id": str(x.get("id") or f"leave-{i}"), "name": str(x.get("name") or ""),
         "date": str(x.get("date") or "")[:10], "note": str(x.get("note") or "")}
        for i, x in enumerate(state["leaves"])
        if isinstance(x, dict) and x.get("name") and x.get("date")
        and not is_removed(name=x.get("name", ""))
    ]
    state["leaves"] = ensure_malak_permission(state["leaves"])
    if not isinstance(state["profiles"], dict):
        state["profiles"] = {}
    clean_profiles = {}
    for name, prof in state["profiles"].items():
        if is_removed(name=name) or not isinstance(prof, dict):
            continue
        try:
            allowance = int(prof.get("vacationAllowance", 21))
        except (TypeError, ValueError):
            allowance = 21
        clean_profiles[str(name)] = {
            "phone": str(prof.get("phone") or "")[:40],
            "notes": str(prof.get("notes") or "")[:1000],
            "vacationAllowance": max(0, min(365, allowance)),
        }
    state["profiles"] = clean_profiles
    if "overrides" not in incoming:
        # Older dashboard / partial save must not wipe punch edits.
        state["overrides"] = load_state().get("overrides", [])
    if not isinstance(state["overrides"], list):
        state["overrides"] = []
    clean_overrides = {}
    for o in state["overrides"]:
        if not isinstance(o, dict):
            continue
        pin = str(o.get("pin") or "").strip()
        orig = str(o.get("origDt") or "").strip().replace("T", " ")[:19]
        status = str(o.get("status") or "").strip()
        if not pin or is_removed(pin):
            continue
        try:
            datetime.strptime(orig, "%Y-%m-%d %H:%M:%S")
        except ValueError:
            continue
        new_dt = str(o.get("newDt") or "").strip().replace("T", " ")[:19]
        deleted = bool(o.get("deleted"))
        if not deleted:
            try:
                datetime.strptime(new_dt, "%Y-%m-%d %H:%M:%S")
            except ValueError:
                continue
        key = f"{pin}|{orig}|{status}"
        clean_overrides[key] = {
            "key": key, "pin": pin, "origDt": orig, "status": status,
            "newDt": None if deleted else new_dt, "deleted": deleted,
            "note": str(o.get("note") or "")[:200],
        }
    state["overrides"] = list(clean_overrides.values())
    state["notifyEnabled"] = bool(state.get("notifyEnabled"))
    state["notifySound"] = bool(state.get("notifySound", True))
    pw = state.get("password")
    if not (isinstance(pw, dict) and pw.get("salt") and pw.get("hash")):
        state["password"] = None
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


def verify_password(password):
    state = load_state()
    if not password_is_set(state):
        return False
    record = hash_password(str(password or ""), state["password"]["salt"])
    return hmac.compare_digest(record["hash"], state["password"]["hash"])


def set_password_record(record):
    state = load_state()
    state["password"] = record
    return write_state(state)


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
        out.append({"id": m.get("id"), "name": m.get("name"), "pin": "",
                    "dt": dt, "origDt": dt, "status": "", "key": "",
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


def make_backup(force=False):
    """Copy attendance/state/users into backups/YYYY-MM-DD once per day.
    Keeps the newest 30 daily folders. Returns (date, created)."""
    today = datetime.now().strftime("%Y-%m-%d")
    dest = os.path.join(BACKUPS_DIR, today)
    with LOCK:
        if os.path.isdir(dest) and not force:
            return today, False
        os.makedirs(dest, exist_ok=True)
        for src in (ATT_CSV, STATE_JSON, USERS_CSV):
            if os.path.exists(src):
                shutil.copy2(src, os.path.join(dest, os.path.basename(src)))
        # prune older than newest 30
        try:
            dates = sorted(n for n in os.listdir(BACKUPS_DIR)
                           if re.fullmatch(r"\d{4}-\d{2}-\d{2}", n))
            for old in dates[:-30]:
                shutil.rmtree(os.path.join(BACKUPS_DIR, old), ignore_errors=True)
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
    info = backup_info()
    if not info["lastBackup"]:
        make_backup(force=True)
        info = backup_info()
    folder = os.path.join(BACKUPS_DIR, info["lastBackup"])
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for name in ("attendance.csv", "state.json", "users.csv"):
            path = os.path.join(folder, name)
            if os.path.exists(path):
                z.write(path, arcname=name)
    return info["lastBackup"], buf.getvalue()


# ------------------------------------------------------------------ photos
def photo_path(pin):
    if not re.fullmatch(r"\d{1,10}", str(pin or "")) or is_removed(pin):
        return None
    for ext in ("jpg", "png", "webp"):
        path = os.path.join(PHOTOS_DIR, f"{pin}.{ext}")
        if os.path.exists(path):
            return path
    return None


def save_photo(pin, data_url):
    if not re.fullmatch(r"\d{1,10}", str(pin or "")) or is_removed(pin):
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


def _fetch(url, max_bytes):
    req = urllib.request.Request(
        url, headers={"User-Agent": f"FHG-Attendence/{APP_VERSION}",
                      "Cache-Control": "no-cache"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = resp.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("download too large")
    return data


def _validate_update(manifest, files):
    """Raise ValueError unless the downloaded code is exactly the code
    version.json promised and it actually runs."""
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
    # Self-test: the new server must start far enough to report its
    # version, without binding the port or touching any data file.
    staging = os.path.join(BASE, ".update-staging")
    os.makedirs(staging, exist_ok=True)
    probe = os.path.join(staging, "server.py")
    with open(probe, "wb") as f:
        f.write(files["server.py"])
    env = dict(os.environ, FHG_SELFTEST="1", FHG_UPDATE_DISABLE="1")
    out = subprocess.run([sys.executable, probe], env=env, cwd=staging,
                         capture_output=True, text=True, timeout=20)
    if out.returncode != 0 or str(manifest["version"]) not in out.stdout:
        raise ValueError("new server.py failed its self-test")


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
        stamp = int(time.time())
        manifest = json.loads(_fetch(
            f"{UPDATE_BASE_URL}version.json?t={stamp}", 65536)
            .decode("utf-8"))
        new_version = str(manifest.get("version") or "")
        if not new_version:
            raise ValueError("version.json has no version")
        if _version_tuple(new_version) <= _version_tuple(APP_VERSION):
            _set_update("up-to-date", available=new_version)
            return update_info()
        limits = {"server.py": 2_000_000, "dashboard.html": 5_000_000}
        files = {name: _fetch(f"{UPDATE_BASE_URL}{name}?t={stamp}",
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
        _set_update("updating", available=new_version)
        print(f"Updated code {APP_VERSION} -> {new_version}; "
              f"old code backed up in {backup_dir}", flush=True)
        if restart:
            threading.Timer(1.5, _restart_server).start()
        return update_info()
    except Exception as exc:  # network down, repo not published yet, bad file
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
        time.sleep(UPDATE_INTERVAL_SEC)


def api_data():
    users = load_users()
    state = load_state()
    punches = apply_overrides(load_punches(users), state) + manual_punches(state)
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
    public_state = {k: v for k, v in state.items() if k != "password"}
    public_state["pwSet"] = password_is_set(state)
    return {
        "employees": employees,
        "punches": punches,
        "state": public_state,
        "firstDay": punches[0]["dt"][:10] if punches else None,
        "lastPunch": punches[-1]["dt"] if punches else None,
        "deviceSeen": LAST_DEVICE_SEEN.isoformat(timespec="seconds") if LAST_DEVICE_SEEN else None,
        "serverTime": datetime.now().isoformat(timespec="seconds"),
        "backup": backup_info(),
        "update": update_info(),
    }


def dashboard_html():
    with open(DASHBOARD_HTML, encoding="utf-8") as f:
        page = f.read()
    boot = json.dumps(api_data(), ensure_ascii=False).replace("</", "<\\/")
    return page.replace("/*__GYM_BOOT__*/null", boot).encode("utf-8")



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
    editing surfaces removed. Not labelled as a copy anywhere."""
    data = api_data()
    data["snapshot"] = True
    if isinstance(data.get("state"), dict):
        data["state"]["pwSet"] = False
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
    boot = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    page = page.replace("/*__GYM_BOOT__*/null", boot)
    return page.encode("utf-8")

def redact_removed(text):
    """Drop terminal lines belonging to removed employees before the
    raw log is written, so their punches are not stored anywhere."""
    kept = []
    for line in text.splitlines():
        first = line.strip().split("\t")[0].strip()
        if is_removed(first):
            continue
        if any(is_removed(pin) and f"PIN={pin}" in line.replace("\t", " ").split()
               for pin in REMOVED_PINS):
            continue
        if any(f"Name={n}" in line for n in ("Hassan", "Jana")):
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
            if cleaned != original.rstrip("\n"):
                tmp = RAW_LOG + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    f.write(cleaned + ("\n" if cleaned else ""))
                os.replace(tmp, RAW_LOG)
    # state.json: load_state already strips removed manual/rest.
    if os.path.exists(STATE_JSON):
        try:
            save_state(load_state())
        except (ValueError, OSError):
            pass
    if removed:
        print(f"Purged {removed} punch(es) of removed employee(s) "
              f"from attendance.csv", flush=True)
    return removed


# --------------------------------------------------------- import merge
def merge_import():
    """Merge attendance-import.csv into attendance.csv at startup.

    Karim can copy attendance.csv from his laptop to the gym PC as
    attendance-import.csv; rows already on the gym PC (e.g. today's
    punch) are kept, import rows are appended only when their
    (pin, datetime, status) key is new, and removed pins (Hassan
    pin 2, Jana pin 7) are skipped. On success the import file is renamed to
    attendance-import-merged.csv so it never merges twice. If the
    import file cannot be read, it is left in place and the server
    still starts."""
    if not os.path.exists(IMPORT_CSV):
        return 0
    try:
        with open(IMPORT_CSV, newline="", encoding="utf-8-sig") as f:
            rows = [r for r in csv.reader(f) if r and any(c.strip() for c in r)]
    except OSError as exc:
        print(f"Could not read attendance-import.csv ({exc}); "
              f"left in place, nothing imported", flush=True)
        return 0

    # Column mapping: use the header when present, else assume the
    # standard attendance.csv order pin,datetime,status,verify,raw.
    idx = {"pin": 0, "datetime": 1, "status": 2, "verify": 3, "raw": 4}
    if rows:
        header = [c.strip().lower() for c in rows[0]]
        if "pin" in header and "datetime" in header:
            idx = {name: (header.index(name) if name in header else -1)
                   for name in idx}
            rows = rows[1:]

    def cell(row, name):
        i = idx[name]
        return row[i].strip() if 0 <= i < len(row) else ""

    imported = duplicates = removed = invalid = 0
    try:
        with LOCK:
            keys = existing_keys()
            new_rows = []
            for row in rows:
                pin = cell(row, "pin")
                when = cell(row, "datetime")
                status = cell(row, "status")
                verify = cell(row, "verify")
                if not pin or not when:
                    invalid += 1
                    continue
                if is_removed(pin):
                    removed += 1
                    continue
                try:
                    datetime.strptime(when, "%Y-%m-%d %H:%M:%S")
                except ValueError:
                    invalid += 1
                    continue
                key = (pin, when, status)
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
                with open(ATT_CSV, "a", newline="", encoding="utf-8-sig") as f:
                    w = csv.writer(f)
                    if need_header:
                        w.writerow(["pin", "datetime", "status", "verify", "raw"])
                    w.writerows(new_rows)
                imported = len(new_rows)
            # Rename only after the merge above succeeded, so a failed
            # merge can simply be retried on the next start.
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
          f"{invalid} invalid row(s) skipped); "
          f"import file renamed to {os.path.basename(target)}",
          flush=True)
    return imported


# ---------------------------------------------------------------- handler
class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        log_raw(f"{self.client_address[0]} {fmt % args}")

    def reply(self, code, body, ctype="text/plain; charset=utf-8", filename=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        # Never let a browser/proxy serve a stale dashboard or API reply
        # after an auto-update: every reply is explicitly uncacheable.
        self.send_header("Cache-Control",
                         "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Pragma", "no-cache")
        self.send_header("Expires", "0")
        if filename:
            self.send_header("Content-Disposition", f'attachment; filename="{filename}"')
        self.end_headers()
        self.wfile.write(body)

    def reply_json(self, code, obj):
        self.reply(code, json.dumps(obj, ensure_ascii=False),
                   "application/json; charset=utf-8")

    def do_GET(self):
        global LAST_DEVICE_SEEN
        u = urlparse(self.path)
        q = parse_qs(u.query)
        if u.path in ("/", "/index.html"):
            try:
                return self.reply(200, dashboard_html(), "text/html; charset=utf-8")
            except OSError:
                return self.reply(500, "dashboard.html is missing next to server.py\n")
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
                    return self.reply(200, f.read(), "text/csv; charset=utf-8",
                                      "attendance-raw.csv")
            return self.reply(404, "no attendance.csv yet\n")
        if "/iclock/" in u.path:
            LAST_DEVICE_SEEN = datetime.now()
            log_raw(f"GET {self.path}")
        if u.path.rstrip("/").endswith("/iclock/cdata"):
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

    def do_POST(self):
        global LAST_DEVICE_SEEN
        u = urlparse(self.path)
        q = parse_qs(u.query)
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        text = raw.decode("utf-8", errors="replace")

        if u.path == "/api/state":
            try:
                state = save_state(json.loads(text or "{}"))
            except (ValueError, OSError) as exc:
                return self.reply_json(400, {"ok": False, "error": str(exc)})
            return self.reply_json(200, {"ok": True, "manual": len(state["manual"])})

        if u.path == "/api/password":
            try:
                payload = json.loads(text or "{}")
            except ValueError:
                return self.reply_json(400, {"ok": False, "error": "bad json"})
            action = str(payload.get("action") or "")
            if action == "verify":
                return self.reply_json(200, {
                    "ok": True,
                    "pwSet": password_is_set(),
                    "valid": verify_password(payload.get("password")),
                })
            if action in ("set", "remove"):
                if password_is_set() and not verify_password(payload.get("current")):
                    return self.reply_json(403, {"ok": False,
                                                 "error": "current password wrong",
                                                 "pwSet": True})
                if action == "remove":
                    set_password_record(None)
                    return self.reply_json(200, {"ok": True, "pwSet": False})
                new_pw = str(payload.get("password") or "")
                if len(new_pw) < 4:
                    return self.reply_json(400, {"ok": False,
                                                 "error": "password too short",
                                                 "pwSet": password_is_set()})
                set_password_record(hash_password(new_pw))
                return self.reply_json(200, {"ok": True, "pwSet": True})
            return self.reply_json(400, {"ok": False, "error": "bad action"})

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
        if u.path == "/api/photo":
            try:
                payload = json.loads(text or "{}")
                url = save_photo(str(payload.get("pin") or ""),
                                 str(payload.get("data") or ""))
            except (ValueError, OSError) as exc:
                return self.reply_json(400, {"ok": False, "error": str(exc)})
            return self.reply_json(200, {"ok": True, "photo": url})

        table = (q.get("table") or [""])[0].upper()
        log_raw(f"POST {self.path}\n{redact_removed(text)}")
        if "/iclock/" in u.path:
            LAST_DEVICE_SEEN = datetime.now()
        lines = [ln for ln in text.splitlines() if ln.strip()]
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

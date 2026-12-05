#!/usr/bin/env python3
"""
DEIZZEN VELTRIX — Ultimate VPS Control Center  (build 2.1, Targeted Corrections + Message Editor)

Genuine server-changing modules in this build:
  * Dashboard (live system, network, vnStat, real per-protocol port/config verification)
  * SSH Account Management (create, list, view, edit, reset, renew, suspend, activate, delete, config)
  * Xray / V2Ray Core Management (detect/install Xray, validate config, atomic apply + rollback)
  * Genuine Proxy Account Management: VLESS, Trojan, VMess, Shadowsocks (SS-2022 multi-user / AEAD)
  * Transport & TLS Setup (TCP, WebSocket, TLS via Certbot or OpenSSL self-signed, Nginx WS snippet)
  * Per-Account Traffic & Quota Accounting (Xray/V2Ray Stats API -reset=true; SSH via iptables xt_owner)
  * Unified Expiry & Quota Enforcement across SSH and all proxy protocols (--sweep / --traffic-sync)
  * Centralized Server Welcome Message (SSH MOTD + optional sshd Banner; honest proxy note/remark)
  * Firewall Management (active ufw / nftables / iptables detection, IPv4/IPv6 block/unblock, persistence)
  * Coherent SSH Authentication Policy (distinguishes root/admin keys from customer SSH passwords)
  * Verified Backup & Restore (SHA-256, manifest metadata, pre-restore safety backup, config validation)
  * SSL Certificate Management, DNS Diagnostics, Cron Task Manager, Audit Log

Usage:
  sudo python3 veltrix.py                interactive panel (LIVE)
  python3 veltrix.py --dry-run           simulates commands/files without modifying the server
  sudo python3 veltrix.py --sweep        sync traffic, enforce expiry & quotas, and exit (cron)
  sudo python3 veltrix.py --traffic-sync sync per-account traffic & enforce quotas, and exit (cron)
  sudo python3 veltrix.py --backup       create a verified configuration backup and exit (cron)
  python3 veltrix.py --check             health check: tools, core, folders, registry, firewall
"""
import argparse
import base64
import getpass
import glob
import grp
import hashlib
import ipaddress
import json
import os
import platform
import re
import secrets
import shlex
import shutil
import socket
import string
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import uuid as uuid_lib
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta

if sys.version_info < (3, 8):
    sys.exit("DEIZZEN VELTRIX needs Python 3.8 or newer.")

try:
    import pwd
except ImportError:
    sys.exit("DEIZZEN VELTRIX needs Linux (a VPS or Termux with proot).")

VERSION = "2.1-protocols"
HOME_DIR = os.environ.get("VELTRIX_HOME", "/etc/veltrix")
BACKUP_DIR = os.environ.get("VELTRIX_BACKUPS", "/var/backups/veltrix")
CERT_DIR = os.path.join(HOME_DIR, "certs")
REGISTRY = os.path.join(HOME_DIR, "accounts.json")
AUDIT_LOG = os.path.join(HOME_DIR, "audit.log")
MSG_CONFIG = os.path.join(HOME_DIR, "server_message.json")
MSG_FILE = os.path.join(HOME_DIR, "server_message.txt")
SSH_BANNER_FILE = os.path.join(HOME_DIR, "ssh_banner.txt")
SSH_BANNER_CONF = "/etc/ssh/sshd_config.d/99-veltrix-banner.conf"
SSH_LIMITS_FILE = "/etc/security/limits.d/99-veltrix.conf"
MOTD_FILE = "/etc/motd"
CRON_FILE = "/etc/cron.d/veltrix"
DRY_RUN = False

USER_RE = re.compile(r"[a-z_][a-z0-9_-]{2,31}")
PROXY_PROTOS = ("vless", "trojan", "vmess", "shadowsocks")
ALL_PROTOS = ("ssh",) + PROXY_PROTOS

BLUE = "\033[94m"
CYAN = "\033[96m"
GREEN = "\033[92m"
YELLOW = "\033[93m"
RED = "\033[91m"
MAGENTA = "\033[95m"
WHITE = "\033[97m"
GREY = "\033[90m"
DIM = "\033[90m"
BOLD = "\033[1m"
RESET = "\033[0m"

MSG_COLORS = {
    "blue": BLUE,
    "cyan": CYAN,
    "green": GREEN,
    "yellow": YELLOW,
    "red": RED,
    "magenta": MAGENTA,
    "white": WHITE,
    "grey": GREY,
    "default": "",
}


# ───────────────────────────── UI helpers ─────────────────────────────
def clear():
    if sys.stdout.isatty():
        print("\033[H\033[2J\033[3J", end="")


def width():
    return max(60, min(shutil.get_terminal_size((92, 28)).columns, 114))


def line(char="─"):
    print(BLUE + char * width() + RESET)


def is_root():
    return hasattr(os, "geteuid") and os.geteuid() == 0


def mode_banner():
    if DRY_RUN:
        return YELLOW + "  DRY-RUN MODE — simulated preview only; NO files, accounts, or services are changed" + RESET
    if not is_root():
        return RED + "  NOT ROOT — read-only views work; changes need: sudo python3 veltrix.py" + RESET
    return GREEN + "  LIVE MODE — actions change this server" + RESET


def header(section="ULTIMATE VPS CONTROL CENTER"):
    clear()
    w = width()
    print(CYAN + BOLD + "╔" + "═" * (w - 2) + "╗" + RESET)
    print(CYAN + BOLD + "║" + RESET + "DEIZZEN VELTRIX".center(w - 2) + CYAN + BOLD + "║" + RESET)
    print(CYAN + BOLD + "║" + RESET + section.center(w - 2) + CYAN + BOLD + "║" + RESET)
    print(CYAN + BOLD + "╚" + "═" * (w - 2) + "╝" + RESET)
    print(mode_banner())
    line()


def pause():
    try:
        input("\nPress Enter to continue...")
    except EOFError:
        pass


def fail(msg):
    print(f"{RED}{msg}{RESET}")
    pause()


def dry_banner(summary_lines=None):
    print(f"\n{YELLOW}{BOLD}[DRY-RUN / SIMULATED]{RESET} {YELLOW}No changes were written to disk or applied to the server.{RESET}")
    if summary_lines:
        for item in summary_lines:
            print(f"{DIM}  -> {item}{RESET}")


def confirm(prompt, typed=None):
    if typed:
        return input(f"{prompt} Type {BOLD}{typed}{RESET} to confirm: ").strip() == typed
    return input(f"{prompt} [y/N]: ").strip().lower() in ("y", "yes")


def ask_int(prompt, default, lo, hi):
    raw = input(prompt).strip()
    if not raw:
        return default
    if raw.isdigit() and lo <= int(raw) <= hi:
        return int(raw)
    print(f"{RED}Enter a number from {lo} to {hi}.{RESET}")
    return None


def ask_float(prompt, default, lo, hi):
    raw = input(prompt).strip()
    if not raw:
        return default
    try:
        val = float(raw)
    except ValueError:
        print(f"{RED}Enter a valid number from {lo} to {hi}.{RESET}")
        return None
    if lo <= val <= hi:
        return val
    print(f"{RED}Enter a number from {lo} to {hi}.{RESET}")
    return None


# ───────────────────────────── system helpers ─────────────────────────────
def run(args, timeout=10, input_text=None):
    """Run a command without a shell. Returns (returncode, stdout, stderr)."""
    try:
        p = subprocess.run(args, input=input_text, capture_output=True, text=True, timeout=timeout)
        return p.returncode, (p.stdout or "").strip(), (p.stderr or "").strip()
    except FileNotFoundError:
        return 127, "", f"{args[0]}: command not found"
    except subprocess.TimeoutExpired:
        return 124, "", "timed out"
    except OSError as exc:
        return 126, "", str(exc)


def out_of(args, timeout=5):
    rc, out, _ = run(args, timeout)
    return out if rc == 0 else ""


def act(args, input_text=None, timeout=60):
    """Run a state-changing command. In dry-run it is ONLY printed and marked simulated."""
    if DRY_RUN:
        print(f"{DIM}[dry-run CMD] {shlex.join(args)}{RESET}")
        return False, "DRY_RUN_SIMULATED"
    rc, out, err = run(args, timeout, input_text)
    if args and args[0] == "systemctl":
        _unit_cache.clear()
    return rc == 0, (err or out)


def read_text(path):
    try:
        with open(path, encoding="utf-8", errors="ignore") as fh:
            return fh.read()
    except OSError:
        return ""


def atomic_write(path, text, mode=0o644, uid=None, gid=None):
    """Safely write text to path via temp file + fsync + os.replace."""
    if DRY_RUN:
        print(f"{DIM}[dry-run FILE] write {path} (mode {oct(mode)}){RESET}")
        return False, "DRY_RUN_SIMULATED"
    parent = os.path.dirname(path) or "."
    try:
        os.makedirs(parent, exist_ok=True)
        fd, tmp = tempfile.mkstemp(prefix=".veltrix.", dir=parent)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(text)
                fh.flush()
                os.fsync(fh.fileno())
            os.chmod(tmp, mode)
            if uid is not None and gid is not None:
                os.chown(tmp, uid, gid)
            os.replace(tmp, path)
            return True, ""
        except OSError as exc:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            return False, str(exc)
    except OSError as exc:
        return False, str(exc)


def human_bytes(value):
    value = float(max(0, value))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1024 or unit == "TB":
            return f"{value:.1f} {unit}"
        value /= 1024


def ensure_dirs():
    if DRY_RUN:
        return True
    try:
        os.makedirs(HOME_DIR, mode=0o700, exist_ok=True)
        os.makedirs(BACKUP_DIR, mode=0o700, exist_ok=True)
        os.makedirs(CERT_DIR, mode=0o700, exist_ok=True)
        return True
    except OSError:
        return False


def audit(action, detail=""):
    """Log admin events without recording secrets."""
    if DRY_RUN:
        return
    try:
        if not ensure_dirs():
            return
        try:
            who = os.environ.get("SUDO_USER") or getpass.getuser()
        except Exception:
            who = "unknown"
        if os.path.exists(AUDIT_LOG) and os.path.getsize(AUDIT_LOG) > 5 * 1024 * 1024:
            for i in (2, 1):
                if os.path.exists(f"{AUDIT_LOG}.{i}"):
                    os.replace(f"{AUDIT_LOG}.{i}", f"{AUDIT_LOG}.{i + 1}")
            os.replace(AUDIT_LOG, AUDIT_LOG + ".1")
        with open(AUDIT_LOG, "a", encoding="utf-8") as fh:
            fh.write(f"{datetime.now().isoformat(timespec='seconds')} {who} {action} {detail}\n")
        os.chmod(AUDIT_LOG, 0o600)
    except OSError:
        pass


def need_root():
    if DRY_RUN or is_root():
        return True
    fail("This action needs root. Start the panel with: sudo python3 veltrix.py")
    return False


def user_exists(name):
    try:
        pwd.getpwnam(name)
        return True
    except KeyError:
        return False


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ───────────────────────────── registry ─────────────────────────────
def _normalize_registry(data):
    if not isinstance(data, dict) or not isinstance(data.get("accounts"), dict):
        raise ValueError("unexpected registry structure")
    data.setdefault("blocked", [])
    data.setdefault("settings", {})
    for name, rec in list(data["accounts"].items()):
        if not isinstance(rec, dict):
            del data["accounts"][name]
            continue
        rec.setdefault("proto", "ssh")
        rec.setdefault("created", date.today().isoformat())
        rec.setdefault("expiry", date.today().isoformat())
        rec.setdefault("status", "ACTIVE")
        rec.setdefault("note", "")
        rec.setdefault("quota_bytes", 0)
        rec.setdefault("max_conns", 1 if rec.get("proto") == "ssh" else 0)
        rec.setdefault("rx_bytes", 0)
        rec.setdefault("tx_bytes", 0)
        rec.setdefault("daily_traffic", {})
        rec.setdefault("monthly_traffic", {})
    return data


def _read_registry(path):
    with open(path, encoding="utf-8") as fh:
        return _normalize_registry(json.load(fh))


def load_registry():
    try:
        return _read_registry(REGISTRY)
    except ValueError:
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        try:
            os.replace(REGISTRY, f"{REGISTRY}.corrupt-{stamp}")
            print(f"{YELLOW}accounts.json was unreadable; moved aside as .corrupt-{stamp}{RESET}")
        except OSError:
            pass
    except OSError:
        pass
    try:
        return _read_registry(REGISTRY + ".bak")
    except (ValueError, OSError):
        return {"accounts": {}, "blocked": [], "settings": {}}


def save_registry(data):
    """Atomic registry persistence. NEVER claims success in DRY_RUN or on write failure."""
    if DRY_RUN:
        print(f"{DIM}[dry-run FILE] update registry {REGISTRY}{RESET}")
        return False
    if not ensure_dirs():
        print(f"{RED}Cannot write {HOME_DIR}.{RESET}")
        return False
    tmp = REGISTRY + ".tmp"
    try:
        if os.path.exists(REGISTRY):
            try:
                shutil.copy2(REGISTRY, REGISTRY + ".bak")
                os.chmod(REGISTRY + ".bak", 0o600)
            except OSError:
                pass
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2, sort_keys=True)
            fh.flush()
            os.fsync(fh.fileno())
        os.chmod(tmp, 0o600)
        os.replace(tmp, REGISTRY)
        return True
    except OSError as exc:
        try:
            if os.path.exists(tmp):
                os.unlink(tmp)
        except OSError:
            pass
        audit("registry-save-fail", str(exc))
        print(f"{RED}CRITICAL: Cannot save registry ({REGISTRY}): {exc}{RESET}")
        return False


def accounts_by_proto(reg, proto):
    return {k: v for k, v in reg["accounts"].items() if v.get("proto") == proto}


def ssh_accounts(reg):
    return accounts_by_proto(reg, "ssh")


def status_of(rec):
    if rec.get("status") == "SUSPENDED":
        return "SUSPENDED"
    if rec.get("expiry", "9999-12-31") < date.today().isoformat():
        return "EXPIRED"
    q = int(rec.get("quota_bytes", 0) or 0)
    used = int(rec.get("rx_bytes", 0) or 0) + int(rec.get("tx_bytes", 0) or 0)
    if q > 0 and used >= q:
        return "QUOTA-HIT"
    return "ACTIVE"


def days_left(rec):
    try:
        return (date.fromisoformat(rec["expiry"]) - date.today()).days
    except (KeyError, ValueError):
        return 0


def status_color(status):
    if status == "ACTIVE":
        return GREEN
    if status in ("EXPIRED", "QUOTA-HIT"):
        return YELLOW
    return RED


def ssh_sessions():
    counts = {}
    for row in out_of(["ps", "-eo", "user:32=,comm="]).splitlines():
        parts = row.split(None, 1)
        if len(parts) == 2 and parts[1].startswith("sshd"):
            counts[parts[0]] = counts.get(parts[0], 0) + 1
    return counts


# ───────────────────────────── live data ─────────────────────────────
_pubip = {"v": None, "t": 0.0, "busy": False}
_pub_done = threading.Event()


def _refresh_public_ip():
    found = None
    try:
        with urllib.request.urlopen("https://api.ipify.org", timeout=2) as resp:
            cand = resp.read().decode().strip()
            ipaddress.ip_address(cand)
            found = cand
    except Exception:
        pass
    if found:
        _pubip["v"] = found
    _pubip["t"] = time.time()
    _pubip["busy"] = False
    _pub_done.set()


def public_ip(wait=1.0):
    if os.environ.get("VELTRIX_NO_PUBLIC_IP"):
        return None
    if _pubip["t"] and time.time() - _pubip["t"] < 600:
        return _pubip["v"]
    if not _pubip["busy"]:
        _pubip["busy"] = True
        _pub_done.clear()
        threading.Thread(target=_refresh_public_ip, daemon=True).start()
    _pub_done.wait(wait)
    return _pubip["v"]


def local_ips():
    v4 = re.findall(r"inet (\d+\.\d+\.\d+\.\d+)", out_of(["ip", "-4", "-o", "addr", "show", "scope", "global"]))
    v6 = re.findall(r"inet6 ([0-9a-f:]+)", out_of(["ip", "-6", "-o", "addr", "show", "scope", "global"]))
    if not v4:
        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.connect(("192.0.2.1", 80))
            v4 = [sock.getsockname()[0]]
            sock.close()
        except OSError:
            pass
    return sorted(set(v4)), sorted(set(v6))


VIRTUAL_IF = ("lo", "docker", "veth", "br-", "virbr", "cni", "flannel")


def read_cpu():
    rows = read_text("/proc/stat").splitlines()
    if not rows or not rows[0].startswith("cpu "):
        return None
    try:
        nums = list(map(int, rows[0].split()[1:]))
    except ValueError:
        return None
    if len(nums) < 4:
        return None
    return sum(nums), nums[3] + (nums[4] if len(nums) > 4 else 0)


def read_net():
    rx = tx = 0
    seen = False
    for row in read_text("/proc/net/dev").splitlines()[2:]:
        if ":" not in row:
            continue
        name, values = row.split(":", 1)
        name = name.strip()
        if name.startswith(VIRTUAL_IF):
            continue
        fields = values.split()
        if len(fields) >= 9:
            rx += int(fields[0])
            tx += int(fields[8])
            seen = True
    return (rx, tx) if seen else None


def sample_load(window=0.5):
    c0, n0, t0 = read_cpu(), read_net(), time.time()
    time.sleep(window)
    c1, n1 = read_cpu(), read_net()
    dt = max(time.time() - t0, 0.01)
    cpu = None
    if c0 and c1 and c1[0] - c0[0] > 0:
        total, idle = c1[0] - c0[0], c1[1] - c0[1]
        cpu = max(0.0, min(100.0, 100.0 * (total - idle) / total))
    rate = None
    if n0 and n1:
        rate = (max(0, n1[0] - n0[0]) / dt, max(0, n1[1] - n0[1]) / dt)
    return cpu, rate


def vnstat_totals(period):
    if not shutil.which("vnstat"):
        return None, "vnStat not installed (apt install vnstat)"
    rc, out, _ = run(["vnstat", "--json", period], timeout=5)
    if rc != 0 or not out:
        return None, "vnStat unavailable"
    try:
        data = json.loads(out)
    except ValueError:
        return None, "vnStat data unreadable (vnStat 2.x required)"
    now = datetime.now()
    key = {"d": "day", "m": "month", "h": "hour"}[period]
    rx = tx = 0
    found = False
    for iface in data.get("interfaces", []):
        for entry in iface.get("traffic", {}).get(key, []):
            d = entry.get("date", {})
            if d.get("year") != now.year or d.get("month") != now.month:
                continue
            if period in ("d", "h") and d.get("day") != now.day:
                continue
            if period == "h" and entry.get("time", {}).get("hour") != now.hour:
                continue
            r, t = entry.get("rx", 0), entry.get("tx", 0)
            rx += r.get("bytes", 0) if isinstance(r, dict) else r
            tx += t.get("bytes", 0) if isinstance(t, dict) else t
            found = True
    if not found:
        return None, "No vnStat records yet"
    return (rx, tx), ""


def traffic_usage(period):
    totals, msg = vnstat_totals(period)
    return msg if totals is None else f"Download {human_bytes(totals[0])} | Upload {human_bytes(totals[1])}"


_unit_cache = {}
_UNIT_TTL = 3.0
_cache = {}
_conn_tests = {}


def _batch_states(units):
    rc, out, _ = run(["systemctl", "show", "-p", "Id,LoadState,ActiveState"] + [u + ".service" for u in units], timeout=8)
    if rc != 0 or not out:
        return None
    states = {}
    for block in out.split("\n\n"):
        kv = dict(r.split("=", 1) for r in block.splitlines() if "=" in r)
        unit_id = kv.get("Id", "")
        if not unit_id.endswith(".service"):
            continue
        if kv.get("LoadState", "") in ("", "not-found"):
            states[unit_id[:-8]] = "not installed"
        else:
            states[unit_id[:-8]] = kv.get("ActiveState") or "inactive"
    return states or None


def prefetch_states(units):
    if not shutil.which("systemctl"):
        return
    wanted = sorted(set(units))
    states = _batch_states(wanted)
    if states is None:
        return
    now = time.monotonic()
    for unit in wanted:
        _unit_cache[unit] = (now, states.get(unit, "not installed"))


def unit_state(unit):
    if not shutil.which("systemctl"):
        return "n/a"
    hit = _unit_cache.get(unit)
    if hit and time.monotonic() - hit[0] < _UNIT_TTL:
        return hit[1]
    load = out_of(["systemctl", "show", "-p", "LoadState", "--value", unit + ".service"])
    if load in ("", "not-found"):
        state = "not installed"
    else:
        _, out, _ = run(["systemctl", "is-active", unit + ".service"])
        state = out or "inactive"
    _unit_cache[unit] = (time.monotonic(), state)
    return state


def first_unit(units):
    for unit in units:
        state = unit_state(unit)
        if state not in ("not installed", "n/a"):
            return unit, state
    return units[0], unit_state(units[0])


def state_color(state):
    s = state.upper()
    if s in ("ACTIVE", "CONNECTION TEST PASSED", "ENABLED"):
        return GREEN
    if s in ("LISTENING", "RUNNING", "CONFIGURED"):
        return CYAN
    if s in ("NOT CONFIGURED", "NOT INSTALLED", "DISABLED", "UNKNOWN"):
        return YELLOW
    return RED



def listening_ports():
    """Return (set_of_listening_ports, ss_succeeded) via ss."""
    ports = set()
    rc, out, _ = run(["ss", "-H", "-tuln"], timeout=5)
    if rc != 0:
        return ports, False
    for row in out.splitlines():
        cols = row.split()
        if len(cols) >= 5:
            local = cols[4]
            if ":" in local:
                p = local.rsplit(":", 1)[-1]
                if p.isdigit():
                    ports.add(int(p))
    return ports, True


# ───────────────────────────── Xray / V2Ray Core Engine ─────────────────────────────
CORE_CANDIDATES = [
    ("xray", "xray", ["/usr/local/bin/xray", "/usr/bin/xray"],
     ["/usr/local/etc/xray/config.json", "/etc/xray/config.json"]),
    ("v2ray", "v2ray", ["/usr/local/bin/v2ray", "/usr/bin/v2ray"],
     ["/usr/local/etc/v2ray/config.json", "/etc/v2ray/config.json"]),
]


def detect_core():
    """Locate installed Xray (preferred) or V2Ray binary, service unit, and config path."""
    for kind, unit, bins, cfgs in CORE_CANDIDATES:
        bin_path = shutil.which(kind) or next((b for b in bins if os.path.exists(b)), None)
        u_state = unit_state(unit)
        if bin_path or u_state not in ("not installed", "n/a"):
            cfg_path = next((c for c in cfgs if os.path.exists(c)), cfgs[0])
            ver = ""
            if bin_path:
                _, out, err = run([bin_path, "version"], timeout=5)
                ver = (out or err).splitlines()[0] if (out or err) else ""
            return {
                "kind": kind,
                "unit": unit,
                "bin": bin_path,
                "config": cfg_path,
                "service_state": u_state,
                "version": ver,
            }
    return None


def validate_core_config_file(core, path):
    if not os.path.exists(path):
        return False, f"Config file missing: {path}"
    try:
        data = json.loads(read_text(path))
        if not isinstance(data, dict):
            return False, "Root JSON must be an object"
    except ValueError as exc:
        return False, f"Invalid JSON: {exc}"
    if not core or not core.get("bin"):
        return False, "Core binary not found to run schema validation"
    if core["kind"] == "xray":
        rc, out, err = run([core["bin"], "run", "-test", "-config", path], timeout=12)
        return rc == 0, (err or out or "OK")
    rc, out, err = run([core["bin"], "test", "-config", path], timeout=12)
    if rc != 0 and "unknown command" in (err or out).lower():
        rc, out, err = run([core["bin"], "-test", "-config", path], timeout=12)
    return rc == 0, (err or out or "OK")


def load_core_config(core):
    if not core or not os.path.exists(core["config"]):
        return None, "Core config file does not exist"
    try:
        data = json.loads(read_text(core["config"]))
        if not isinstance(data, dict):
            return None, "Config JSON is not an object"
        return data, ""
    except ValueError as exc:
        return None, f"Invalid JSON in {core['config']}: {exc}"


def _core_file_owner(cfg_path):
    """Preserve existing config owner (e.g., xray/nobody) if present."""
    if os.path.exists(cfg_path):
        st = os.stat(cfg_path)
        return st.st_uid, st.st_gid
    return 0, 0


def ensure_core_skeleton(cfg):
    """Ensure API, Stats, Policy, Outbounds and API Routing exist without wiping custom rules."""
    cfg = dict(cfg or {})
    cfg.setdefault("log", {"loglevel": "warning"})
    api = cfg.setdefault("api", {})
    api["tag"] = api.get("tag") or "api"
    services = api.setdefault("services", [])
    if "StatsService" not in services:
        services.append("StatsService")
    cfg.setdefault("stats", {})
    policy = cfg.setdefault("policy", {})
    levels = policy.setdefault("levels", {})
    lvl0 = levels.setdefault("0", {})
    lvl0["statsUserUplink"] = True
    lvl0["statsUserDownlink"] = True
    sys_pol = policy.setdefault("system", {})
    sys_pol["statsInboundUplink"] = True
    sys_pol["statsInboundDownlink"] = True

    inbounds = cfg.setdefault("inbounds", [])
    has_api_in = any(ib.get("tag") == api["tag"] for ib in inbounds if isinstance(ib, dict))
    if not has_api_in and not api.get("listen"):
        inbounds.append({
            "tag": api["tag"],
            "listen": "127.0.0.1",
            "port": 10085,
            "protocol": "dokodemo-door",
            "settings": {"address": "127.0.0.1"},
        })

    outbounds = cfg.setdefault("outbounds", [])
    if not any(isinstance(o, dict) and o.get("protocol") == "freedom" for o in outbounds):
        outbounds.insert(0, {"protocol": "freedom", "tag": "direct"})
    if not any(isinstance(o, dict) and o.get("protocol") == "blackhole" for o in outbounds):
        outbounds.append({"protocol": "blackhole", "tag": "blocked"})

    routing = cfg.setdefault("routing", {})
    routing.setdefault("domainStrategy", "AsIs")
    rules = routing.setdefault("rules", [])
    has_api_rule = any(
        isinstance(r, dict) and api["tag"] in (r.get("inboundTag") or []) and r.get("outboundTag") == api["tag"]
        for r in rules
    )
    if not has_api_rule:
        rules.insert(0, {"type": "field", "inboundTag": [api["tag"]], "outboundTag": api["tag"]})
    return cfg


def core_api_server(cfg):
    if not isinstance(cfg, dict):
        return "127.0.0.1:10085"
    api = cfg.get("api", {})
    if isinstance(api, dict) and api.get("listen"):
        return str(api["listen"])
    api_tag = api.get("tag", "api") if isinstance(api, dict) else "api"
    for ib in cfg.get("inbounds", []):
        if isinstance(ib, dict) and ib.get("tag") == api_tag:
            host = ib.get("listen") or "127.0.0.1"
            port = ib.get("port") or 10085
            return f"{host}:{port}"
    return "127.0.0.1:10085"


def apply_core_config(core, new_cfg, restart_service=True):
    """Validate JSON & core schema, write atomically, restart service, rollback on failure."""
    if not core or not core.get("bin"):
        return False, "No Xray/V2Ray core binary installed."
    cfg_path = core["config"]
    cfg_dir = os.path.dirname(cfg_path) or "/tmp"
    serialized = json.dumps(new_cfg, indent=2)

    if DRY_RUN:
        print(f"{DIM}[dry-run FILE] validate & write {cfg_path}{RESET}")
        if restart_service:
            print(f"{DIM}[dry-run CMD] systemctl restart {core['unit']}.service{RESET}")
        return False, "DRY_RUN_SIMULATED"

    try:
        os.makedirs(cfg_dir, exist_ok=True)
        fd, tmp_path = tempfile.mkstemp(prefix=".veltrix-test-", suffix=".json", dir=cfg_dir)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(serialized)
            fh.flush()
            os.fsync(fh.fileno())
    except OSError as exc:
        return False, f"Cannot create temp config: {exc}"

    try:
        ok, msg = validate_core_config_file(core, tmp_path)
        if not ok:
            return False, f"Core config validation failed: {msg}"

        backup_prev = None
        if os.path.exists(cfg_path):
            backup_prev = cfg_path + ".pre-edit.bak"
            try:
                shutil.copy2(cfg_path, backup_prev)
            except OSError:
                backup_prev = None

        uid, gid = _core_file_owner(cfg_path)
        os.chmod(tmp_path, 0o640)
        try:
            os.chown(tmp_path, uid, gid)
        except OSError:
            pass
        os.replace(tmp_path, cfg_path)
        tmp_path = None

        if restart_service:
            ok_svc, err_svc = act(["systemctl", "restart", core["unit"] + ".service"])
            time.sleep(0.5)
            _unit_cache.pop(core["unit"], None)
            active_now = unit_state(core["unit"]) == "active"
            if not (ok_svc and active_now):
                if backup_prev and os.path.exists(backup_prev):
                    shutil.copy2(backup_prev, cfg_path)
                    act(["systemctl", "restart", core["unit"] + ".service"])
                return False, f"Service restart failed (rolled back): {err_svc}"
        return True, "Validated and applied."
    finally:
        if tmp_path and os.path.exists(tmp_path):
            try:
                os.unlink(tmp_path)
            except OSError:
                pass


def inbound_details(ib):
    """Extract normalized details from an Xray/V2Ray inbound dict."""
    proto = (ib.get("protocol") or "").lower()
    stream = ib.get("streamSettings") or {}
    network = (stream.get("network") or "tcp").lower()
    security = (stream.get("security") or "none").lower()
    port = ib.get("port")
    tag = ib.get("tag") or f"{proto}-{port}"
    ws = stream.get("wsSettings") or {}
    tls = stream.get("tlsSettings") or {}
    reality = stream.get("realitySettings") or {}
    sni = tls.get("serverName") or ""
    if not sni and reality.get("serverNames"):
        sni = reality["serverNames"][0]
    ws_host = ws.get("host") or (ws.get("headers") or {}).get("Host") or ""
    ws_path = ws.get("path") or "/"
    settings = ib.get("settings") or {}
    clients = settings.get("clients")
    if clients is None:
        clients = settings.get("users")
    if clients is None:
        clients = []
    return {
        "tag": tag,
        "proto": proto,
        "port": port,
        "listen": ib.get("listen") or "0.0.0.0",
        "network": network,
        "security": security,
        "ws_path": ws_path,
        "ws_host": ws_host,
        "sni": sni,
        "method": settings.get("method", ""),
        "server_password": settings.get("password", ""),
        "clients": clients,
        "reality_pbk": "",  # server only keeps privateKey; public key stored in registry metadata if created here
        "reality_sid": (reality.get("shortIds") or [""])[0] if reality else "",
    }


def core_inbounds(cfg, proto=None):
    if not isinstance(cfg, dict):
        return []
    out = []
    for ib in cfg.get("inbounds", []):
        if not isinstance(ib, dict):
            continue
        p = (ib.get("protocol") or "").lower()
        if p in PROXY_PROTOS and (proto is None or p == proto):
            out.append(ib)
    return out


def _validate_protocol_inbound_specifics(ib_det):
    """Protocol-specific configuration sanity checks."""
    proto = ib_det["proto"]
    port = ib_det["port"]
    if not isinstance(port, int) or not (1 <= port <= 65535):
        return False, "invalid port"
    if ib_det["security"] == "tls":
        certs = (ib_det.get("stream_raw", {}).get("tlsSettings") or {}).get("certificates") or []
        if not certs:
            return False, "TLS enabled without certificates"
        for c in certs:
            if not (os.path.exists(c.get("certificateFile", "")) and os.path.exists(c.get("keyFile", ""))):
                return False, "TLS cert/key missing on disk"
    if proto == "shadowsocks":
        if not ib_det.get("method"):
            return False, "Shadowsocks cipher method missing"
        if ib_det["method"].startswith("2022-blake3-") and not ib_det.get("server_password"):
            return False, "SS-2022 server password missing"
    if proto == "trojan" and ib_det["security"] == "none":
        return True, "warning: Trojan without TLS"
    return True, "ok"


def _socks5_probe(socks_port, target_host, target_port, payload):
    """Connect through a local SOCKS5 listener and verify exact TCP echo."""
    s = socket.create_connection(("127.0.0.1", socks_port), timeout=4)
    try:
        s.settimeout(4)
        s.sendall(b"\x05\x01\x00")
        resp = s.recv(2)
        if resp != b"\x05\x00":
            return False, f"SOCKS greeting failed ({resp!r})"
        host_b = target_host.encode()
        req = b"\x05\x01\x00\x03" + bytes([len(host_b)]) + host_b + target_port.to_bytes(2, "big")
        s.sendall(req)
        rep = s.recv(10)
        if len(rep) < 2 or rep[1] != 0:
            return False, f"SOCKS connect failed (code {rep[1] if len(rep) > 1 else 'eof'})"
        s.sendall(payload)
        got = b""
        while len(got) < len(payload):
            chunk = s.recv(len(payload) - len(got))
            if not chunk:
                break
            got += chunk
        if got != payload:
            return False, f"echo mismatch ({got!r})"
        return True, "authenticated end-to-end echo OK"
    finally:
        s.close()


def _free_local_port():
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.bind(("127.0.0.1", 0))
    p = sock.getsockname()[1]
    sock.close()
    return p


def test_ssh_connection():
    p = ssh_port()
    try:
        t0 = time.monotonic()
        with socket.create_connection(("127.0.0.1", p), timeout=3) as s:
            s.settimeout(3)
            banner = s.recv(128)
        ms = int((time.monotonic() - t0) * 1000)
        if banner.startswith(b"SSH-2.0-"):
            res = {"status": "CONNECTION TEST PASSED", "detail": f"SSH-2.0 banner verified ({ms}ms)", "tested_at": time.time()}
        else:
            res = {"status": "CONNECTION TEST FAILED", "detail": f"unexpected SSH banner: {banner[:32]!r}", "tested_at": time.time()}
    except OSError as exc:
        res = {"status": "CONNECTION TEST FAILED", "detail": f"TCP connect 127.0.0.1:{p} failed: {exc}", "tested_at": time.time()}
    _conn_tests["ssh"] = res
    return res


def test_protocol_connection(proto, core, cfg, reg):
    """
    Genuine connection test for VLESS/Trojan/VMess/Shadowsocks.
    Uses an ephemeral core client -> live server inbound -> local TCP echo server
    when an active account exists; never fabricates PASSED results.
    """
    if not core or not core.get("bin"):
        res = {"status": "NOT CONFIGURED", "detail": "core binary not installed", "tested_at": time.time()}
        _conn_tests[proto] = res
        return res
    if cfg is None:
        res = {"status": "UNKNOWN", "detail": "core config unreadable", "tested_at": time.time()}
        _conn_tests[proto] = res
        return res
    ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
    if not ibs:
        res = {"status": "NOT CONFIGURED", "detail": f"no {proto.upper()} inbound", "tested_at": time.time()}
        _conn_tests[proto] = res
        return res
    if unit_state(core["unit"]) != "active":
        res = {"status": "CONFIGURED", "detail": f"{core['unit']} service stopped", "tested_at": time.time()}
        _conn_tests[proto] = res
        return res

    ib_det = ibs[0]
    ok_spec, spec_msg = _validate_protocol_inbound_specifics(ib_det)
    if not ok_spec:
        res = {"status": "CONNECTION TEST FAILED", "detail": spec_msg, "tested_at": time.time()}
        _conn_tests[proto] = res
        return res

    active_accts = [
        (n, r) for n, r in accounts_by_proto(reg, proto).items()
        if r.get("inbound_tag") == ib_det["tag"] and status_of(r) == "ACTIVE"
    ]
    if not active_accts:
        # Honest transport-only probe; cannot claim full CONNECTION TEST PASSED without a credential
        try:
            with socket.create_connection(("127.0.0.1", ib_det["port"]), timeout=2):
                pass
            res = {
                "status": "LISTENING",
                "detail": f"port {ib_det['port']} open; add an active {proto.upper()} account to test client auth",
                "tested_at": time.time(),
            }
        except OSError as exc:
            res = {"status": "CONNECTION TEST FAILED", "detail": f"port {ib_det['port']} connect failed: {exc}", "tested_at": time.time()}
        _conn_tests[proto] = res
        return res

    acct_name, rec = active_accts[0]
    target_addr = "127.0.0.1" if ib_det["listen"] in ("0.0.0.0", "::", "127.0.0.1", "") else ib_det["listen"]
    stream_out = {"network": ib_det["network"], "security": ib_det["security"]}
    if ib_det["network"] == "ws":
        ws_out = {"path": ib_det["ws_path"] or "/"}
        if ib_det["ws_host"]:
            ws_out["headers"] = {"Host": ib_det["ws_host"]}
        stream_out["wsSettings"] = ws_out
    if ib_det["security"] == "tls":
        stream_out["tlsSettings"] = {"serverName": ib_det["sni"] or target_addr, "allowInsecure": True}

    if proto == "vless":
        outbound = {
            "protocol": "vless",
            "settings": {"vnext": [{"address": target_addr, "port": ib_det["port"],
                                    "users": [{"id": rec["uuid"], "encryption": "none"}]}]},
            "streamSettings": stream_out,
        }
    elif proto == "vmess":
        outbound = {
            "protocol": "vmess",
            "settings": {"vnext": [{"address": target_addr, "port": ib_det["port"],
                                    "users": [{"id": rec["uuid"], "alterId": 0, "security": "auto"}]}]},
            "streamSettings": stream_out,
        }
    elif proto == "trojan":
        outbound = {
            "protocol": "trojan",
            "settings": {"servers": [{"address": target_addr, "port": ib_det["port"], "password": rec["password"]}]},
            "streamSettings": stream_out,
        }
    elif proto == "shadowsocks":
        pw = f"{ib_det['server_password']}:{rec['password']}" if ib_det["method"].startswith("2022-blake3-") else rec["password"]
        outbound = {
            "protocol": "shadowsocks",
            "settings": {"servers": [{"address": target_addr, "port": ib_det["port"],
                                      "method": ib_det["method"], "password": pw}]},
        }
    else:
        return {"status": "UNKNOWN", "detail": "unsupported protocol", "tested_at": time.time()}

    socks_port = _free_local_port()
    echo_port = _free_local_port()
    client_cfg = {
        "log": {"loglevel": "error"},
        "inbounds": [{"listen": "127.0.0.1", "port": socks_port, "protocol": "socks", "settings": {"udp": False}}],
        "outbounds": [outbound],
    }

    stop_echo = threading.Event()
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", echo_port))
    srv.listen(2)
    srv.settimeout(0.5)

    def _echo_worker():
        while not stop_echo.is_set():
            try:
                conn, _ = srv.accept()
                with conn:
                    data = conn.recv(1024)
                    if data:
                        conn.sendall(data)
            except socket.timeout:
                continue
            except OSError:
                break

    echo_thr = threading.Thread(target=_echo_worker, daemon=True)
    echo_thr.start()

    tmp_cfg = None
    proc = None
    try:
        fd, tmp_cfg = tempfile.mkstemp(prefix=".veltrix-probe-", suffix=".json", dir="/tmp")
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(client_cfg, fh)
        cmd = [core["bin"], "run", "-c", tmp_cfg] if core["kind"] == "xray" else [core["bin"], "run", "-c", tmp_cfg]
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        deadline = time.time() + 3.0
        ready = False
        while time.time() < deadline:
            if proc.poll() is not None:
                break
            try:
                with socket.create_connection(("127.0.0.1", socks_port), timeout=0.25):
                    ready = True
                    break
            except OSError:
                time.sleep(0.1)
        if not ready:
            err_txt = (proc.stderr.read() if proc.stderr else "") if proc.poll() is not None else "client startup timeout"
            res = {"status": "CONNECTION TEST FAILED", "detail": f"probe client failed: {err_txt.strip()[:80]}", "tested_at": time.time()}
        else:
            t0 = time.monotonic()
            ok_e, msg_e = _socks5_probe(socks_port, "127.0.0.1", echo_port, b"VELTRIX-PROBE-OK")
            ms = int((time.monotonic() - t0) * 1000)
            if ok_e:
                res = {"status": "CONNECTION TEST PASSED", "detail": f"live {proto.upper()} client '{acct_name}' -> port {ib_det['port']} ({ms}ms)", "tested_at": time.time()}
            else:
                res = {"status": "CONNECTION TEST FAILED", "detail": f"port {ib_det['port']} failed: {msg_e}", "tested_at": time.time()}
    except Exception as exc:
        res = {"status": "CONNECTION TEST FAILED", "detail": str(exc)[:90], "tested_at": time.time()}
    finally:
        stop_echo.set()
        try:
            srv.close()
        except OSError:
            pass
        if proc and proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
        if tmp_cfg and os.path.exists(tmp_cfg):
            try:
                os.unlink(tmp_cfg)
            except OSError:
                pass
    _conn_tests[proto] = res
    return res


def run_all_connection_tests():
    header("LIVE PROTOCOL CONNECTION TESTS")
    reg = load_registry()
    core = detect_core()
    cfg, cfg_err = load_core_config(core) if core else (None, "core missing")
    print(" Running real protocol checks (SSH banner + ephemeral core client -> live inbound)...\n")
    ssh_r = test_ssh_connection()
    print(f" {'SSH':<14} {state_color(ssh_r['status'])}{ssh_r['status']:<24}{RESET} {ssh_r['detail']}")
    for proto in PROXY_PROTOS:
        r = test_protocol_connection(proto, core, cfg, reg)
        print(f" {proto.upper():<14} {state_color(r['status'])}{r['status']:<24}{RESET} {r['detail']}")
    if cfg_err and core:
        print(f"\n {YELLOW}Core config note: {cfg_err}{RESET}")
    pause()



def protocol_runtime_status(core, cfg_ok, cfg, open_ports, ss_ok, reg):
    """Build real, verified status rows for dashboard & protocol screens."""
    ssh_unit, ssh_st = first_unit(("ssh", "sshd"))
    ssh_p = ssh_port()
    ssh_listening = ssh_p in open_ports
    if ssh_st in ("not installed", "n/a"):
        ssh_real = "Not installed"
    elif ssh_st != "active":
        ssh_real = "Stopped"
    elif ssh_listening:
        ssh_real = "Verified"
    else:
        ssh_real = "Unavailable"

    n_ssh = len(ssh_accounts(reg))
    rows = [{
        "label": "SSH",
        "status": ssh_real,
        "port": str(ssh_p),
        "transport": "TCP",
        "tls": "SSHv2",
        "accounts": f"{len([r for r in ssh_accounts(reg).values() if status_of(r) == 'ACTIVE'])}/{n_ssh}",
        "detail": f"unit={ssh_unit} ({ssh_st})",
    }]

    inbounds = core_inbounds(cfg) if (cfg and cfg_ok) else []
    for proto, title in (("vless", "VLESS"), ("trojan", "Trojan"), ("vmess", "VMess"), ("shadowsocks", "Shadowsocks")):
        accts = accounts_by_proto(reg, proto)
        active_cnt = len([r for r in accts.values() if status_of(r) == "ACTIVE"])
        ibs = [inbound_details(ib) for ib in inbounds if (ib.get("protocol") or "").lower() == proto]
        if not core or not core.get("bin"):
            st = "Not installed"
            port_s, net_s, tls_s, det = "-", "-", "-", "Xray/V2Ray core missing"
        elif not os.path.exists(core["config"]):
            st = "Not configured"
            port_s, net_s, tls_s, det = "-", "-", "-", "config.json missing"
        elif not cfg_ok:
            st = "Config invalid"
            port_s, net_s, tls_s, det = "-", "-", "-", "core config failed validation"
        elif not ibs:
            st = "Not configured"
            port_s, net_s, tls_s, det = "-", "-", "-", f"no {title} inbound in config"
        else:
            ports = [d["port"] for d in ibs if isinstance(d["port"], int)]
            nets = sorted(set(d["network"].upper() for d in ibs))
            secs = sorted(set(d["security"].upper() for d in ibs))
            port_s = ",".join(str(p) for p in ports) or "?"
            net_s = "/".join(nets)
            tls_s = "/".join(secs)
            svc_st = core.get("service_state", "inactive")
            if svc_st != "active":
                st = "Stopped"
                det = f"{core['kind']} service {svc_st}"
            elif any(p in open_ports for p in ports):
                st = "Verified"
                det = f"{core['kind']} listening ({len(ibs)} inbound)"
            else:
                st = "Unavailable"
                det = f"service active, port {port_s} not listening"
        rows.append({
            "label": title,
            "status": st,
            "port": port_s,
            "transport": net_s,
            "tls": tls_s,
            "accounts": f"{active_cnt}/{len(accts)}",
            "detail": det,
        })

    # Transport-specific views (WS)
    for proto, title in (("vless", "VLESS-WebSocket"), ("vmess", "VMess-WebSocket"), ("trojan", "Trojan-WebSocket")):
        ws_ibs = [inbound_details(ib) for ib in inbounds
                  if (ib.get("protocol") or "").lower() == proto and (ib.get("streamSettings") or {}).get("network") == "ws"]
        if not core or not core.get("bin"):
            st, det = "Not installed", "core missing"
        elif not cfg_ok:
            st, det = "Config invalid", "core config invalid"
        elif not ws_ibs:
            st, det = "Not configured", "no WS inbound configured"
        else:
            ports = [d["port"] for d in ws_ibs if isinstance(d["port"], int)]
            if core.get("service_state") != "active":
                st, det = "Stopped", f"port {','.join(map(str, ports))}"
            elif any(p in open_ports for p in ports):
                st, det = "Verified", f"port {','.join(map(str, ports))} path={ws_ibs[0]['ws_path']}"
            else:
                st, det = "Unavailable", "port not listening"
        rows.append({
            "label": title,
            "status": st,
            "port": ",".join(str(d["port"]) for d in ws_ibs) or "-",
            "transport": "WS" if ws_ibs else "-",
            "tls": "/".join(sorted(set(d["security"].upper() for d in ws_ibs))) if ws_ibs else "-",
            "accounts": "-",
            "detail": det,
        })
    return rows


# ───────────────────────────── dashboard ─────────────────────────────
DASH_UNITS = ("ssh", "sshd", "xray", "v2ray", "nginx", "apache2", "httpd", "caddy",
              "systemd-resolved", "dnsmasq", "named", "unbound", "mariadb", "mysql", "postgresql",
              "vnstat", "vnstatd", "fail2ban", "ufw")


def safe(fn, default=None):
    try:
        return fn()
    except Exception:
        return default


def cached(key, ttl, fn):
    hit = _cache.get(key)
    now = time.monotonic()
    if hit and now - hit[0] < ttl:
        return hit[1]
    value = fn()
    _cache[key] = (now, value)
    return value


def _os_name():
    for row in read_text("/etc/os-release").splitlines():
        if row.startswith("PRETTY_NAME="):
            return row.split("=", 1)[1].strip().strip('"')
    return "Unknown Linux"


def _cpu_name():
    for row in read_text("/proc/cpuinfo").splitlines():
        if row.lower().startswith("model name"):
            return row.split(":", 1)[1].strip()
    return "Not detected"


def _web_names():
    names = set()
    for conf in ("/etc/nginx/sites-enabled", "/etc/nginx/conf.d", "/etc/apache2/sites-enabled", "/etc/caddy"):
        if os.path.isdir(conf):
            for root, _, files in os.walk(conf):
                for fname in files:
                    fpath = os.path.join(root, fname)
                    try:
                        st = os.stat(fpath)
                        if st.st_size > 262144:
                            continue
                    except OSError:
                        continue
                    content = read_text(fpath)
                    for match in re.findall(r"(?:server_name|ServerName|ServerAlias)\s+([^;\n{}]+)", content):
                        names.update(n for n in match.split() if "." in n)
    return ", ".join(sorted(names))


def dashboard():
    header("LIVE VPS DASHBOARD")
    reg = load_registry()
    with ThreadPoolExecutor(max_workers=8) as pool:
        f_ips = pool.submit(safe, lambda: cached("ips", 30, local_ips), ([], []))
        f_fqdn = pool.submit(safe, lambda: cached("fqdn", 300, socket.getfqdn), socket.gethostname())
        f_virt = pool.submit(safe, lambda: cached("virt", 3600, lambda: out_of(["systemd-detect-virt"])), "")
        f_web = pool.submit(safe, lambda: cached("web", 60, _web_names), "")
        f_pub = pool.submit(safe, public_ip, None)
        f_units = pool.submit(safe, lambda: prefetch_states(DASH_UNITS))
        f_vn = [pool.submit(safe, lambda p=p: cached("vn:" + p, 15, lambda: traffic_usage(p)), "vnStat unavailable")
                for p in ("d", "m", "h")]
        f_ssh = pool.submit(safe, lambda: len([u for u in ssh_sessions() if u != "root"]), 0)
        f_conn = pool.submit(safe, lambda: len(out_of(["ss", "-Htn", "state", "established"]).splitlines()), 0)
        f_ports = pool.submit(safe, listening_ports, set())
        cpu_pct, rate = sample_load()
        v4, v6 = f_ips.result()
        fqdn, virt, sub_text = f_fqdn.result(), f_virt.result(), f_web.result()
        pub = f_pub.result() or (v4[0] if v4 else "Not detected")
        f_units.result()
        day, month, hour = (f.result() for f in f_vn)
        ssh_users, conns = f_ssh.result(), f_conn.result()
        open_ports = f_ports.result()

    os_name = cached("os", 3600, _os_name)
    host = socket.gethostname()
    parts = read_text("/proc/uptime").split()
    secs = int(float(parts[0])) if parts else 0
    uptime = f"{secs // 86400}d {(secs % 86400) // 3600}h {(secs % 3600) // 60}m"
    load = read_text("/proc/loadavg").split()
    virt = virt or "Physical / unknown"
    domain = fqdn if "." in fqdn else "Not configured (hostname only)"
    sub_text = sub_text or "Not detected in web-server configs"

    print(f"{BOLD}1. DISPLAY PANEL{RESET}")
    print(f" OS: {os_name}")
    print(f" Linux kernel: {platform.release()} | Host: {host}")
    print(f" Current domain: {domain}")
    print(f" VPS / virtualization: {virt}")
    print(f" Public IP: {pub} | Local IP: {', '.join(v4) or 'Not detected'}")
    print(f" IPv6: {', '.join(v6) or 'Not detected'}")
    print(f" Uptime: {uptime} | Load: {' '.join(load[:3]) if load else 'Unavailable'}")
    print(f" Subdomains / web names: {sub_text[:width() - 26]}")
    line()

    mem = {}
    for row in read_text("/proc/meminfo").splitlines():
        bits = row.replace(":", "").split()
        if len(bits) >= 2:
            try:
                mem[bits[0]] = int(bits[1]) * 1024
            except ValueError:
                pass
    total_ram = mem.get("MemTotal", 0)
    used_ram = max(0, total_ram - mem.get("MemAvailable", 0))
    disk = shutil.disk_usage("/")
    cpu_name = cached("cpu", 3600, _cpu_name)
    ram_pct = used_ram / total_ram * 100 if total_ram else 0
    disk_pct = disk.used / disk.total * 100 if disk.total else 0

    print(f"{BOLD}2. SYSTEM PERFORMANCE{RESET}")
    print(f" CPU: {cpu_name}")
    for label, pct, detail in [
        ("CPU usage", cpu_pct or 0, f"{cpu_pct:.1f}%" if cpu_pct is not None else "Unavailable on this device"),
        ("RAM", ram_pct, f"{human_bytes(used_ram)} / {human_bytes(total_ram)} ({ram_pct:.1f}%)"),
        ("Storage", disk_pct, f"{human_bytes(disk.used)} / {human_bytes(disk.total)} ({disk_pct:.1f}%)"),
    ]:
        filled = min(25, int(pct / 4))
        print(f" {label:<12} [{CYAN}{'█' * filled}{'░' * (25 - filled)}{RESET}] {detail}")
    line()

    print(f"{BOLD}3. NETWORK PERFORMANCE{RESET}")
    print(f" Data used today:          {day}")
    print(f" Data used this month:     {month}")
    print(f" Data used current hour:   {hour}")
    print(f" Online SSH users: {ssh_users} | Active TCP connections: {conns}")
    if rate:
        print(f" Live speed: Download {human_bytes(rate[0])}/s | Upload {human_bytes(rate[1])}/s")
    else:
        print(" Live speed: Unavailable")
    line()

    print(f"{BOLD}4. SERVICE & PROTOCOL STATUS{RESET}")
    core = detect_core()
    cfg, cfg_err = load_core_config(core) if core else (None, "Core not installed")
    cfg_ok = False
    if core and cfg is not None:
        cfg_ok, _ = cached(
            f"core_valid:{core['config']}:{os.path.getmtime(core['config']) if os.path.exists(core['config']) else 0}",
            15,
            lambda: validate_core_config_file(core, core["config"]),
        )
    proto_rows = protocol_runtime_status(core, cfg_ok, cfg, open_ports, True, reg)

    print(f" {BOLD}{'PROTOCOL / SERVICE':<18} {'STATUS':<15} {'PORT':<7} {'TRANS':<7} {'TLS':<8} {'ACCTS':<7} DETAILS{RESET}")
    line("─")
    for r in proto_rows:
        st = r["status"]
        print(f" {r['label']:<18} {state_color(st)}{st:<15}{RESET} {r['port']:<7} {r['transport']:<7} "
              f"{r['tls']:<8} {r['accounts']:<7} {r['detail']}")

    web = first_unit(("nginx", "apache2", "httpd", "caddy"))
    dns = first_unit(("systemd-resolved", "dnsmasq", "named", "unbound"))
    db = first_unit(("mariadb", "mysql", "postgresql"))
    fw_name, fw_active, _ = detect_active_firewall()
    msg_cfg = load_message_config()
    msg_st = GREEN + "ENABLED" + RESET if msg_cfg.get("enabled") and msg_cfg.get("message") else DIM + "disabled" + RESET
    core_txt = f"{core['kind']} ({core['service_state']})" if core else "not installed"
    print(f" {'Core Engine':<18} {state_color(core['service_state'] if core else 'not installed')}{core_txt:<15}{RESET} "
          f"{'-':<7} {'-':<7} {'-':<8} {'-':<7} {core['version'][:30] if core and core['version'] else 'install via [5]'}")
    print(f" {'Web / Reverse':<18} {state_color(web[1])}{web[1]:<15}{RESET} {'-':<7} {'-':<7} {'-':<8} {'-':<7} {web[0]}")
    print(f" {'DNS Service':<18} {state_color(dns[1])}{dns[1]:<15}{RESET} {'-':<7} {'-':<7} {'-':<8} {'-':<7} {dns[0]}")
    print(f" {'Firewall':<18} {GREEN if fw_active else YELLOW}{(fw_name + ' active') if fw_active else (fw_name + ' inactive'):<15}{RESET} "
          f"{'-':<7} {'-':<7} {'-':<8} {'-':<7} {len(reg.get('blocked', []))} blocked IP(s)")
    print(f" {'Database':<18} {state_color(db[1])}{db[1]:<15}{RESET} {'-':<7} {'-':<7} {'-':<8} {'-':<7} {db[0]}")
    print(f" {'Welcome Message':<18} {msg_st} (SSH mode: {msg_cfg.get('ssh_mode', 'motd')})")
    line()

    print(f"{BOLD}{CYAN}5. OPEN MENU — MAIN ACTIONS{RESET}")
    for key, name in MENU_ITEMS:
        print(f" [{CYAN}{key:>2}{RESET}] {name}")
    line()
    print(" Select an option below (or [O] for Module Letter Menu, [R] Refresh).")


MENU_ITEMS = [
    ("1", "SSH Account Management"), ("2", "VLESS Management"), ("3", "Trojan Management"),
    ("4", "DNS Management & Diagnostics"), ("5", "Core Server & Transport Management (Xray/VMess/SS)"),
    ("6", "Service Control"), ("7", "SSL Certificate Management"),
    ("8", "Traffic & Quota Management"), ("9", "Expiry & Subscription Management"),
    ("10", "Task Manager & Cron Automation"), ("11", "Backup"), ("12", "Restore"),
    ("W", "Server Welcome Message"), ("M", "MORE ACTIONS"), ("X", "Exit"),
]


# ───────────────────────────── Server Welcome Message (Part 18) ─────────────────────────────
def load_message_config():
    default = {
        "enabled": False,
        "message": "",
        "ssh_mode": "motd",  # motd | banner | both
        "include_in_proxy_remark": True,
        "updated_at": "",
    }
    try:
        data = json.loads(read_text(MSG_CONFIG))
        if isinstance(data, dict):
            default.update(data)
    except ValueError:
        pass
    return default


def _render_motd_block(msg_text):
    start = "# >>> DEIZZEN VELTRIX MESSAGE >>>"
    end = "# <<< DEIZZEN VELTRIX MESSAGE <<<"
    existing = read_text(MOTD_FILE)
    cleaned_lines = []
    skip = False
    for row in existing.splitlines():
        if row.strip() == start:
            skip = True
            continue
        if row.strip() == end:
            skip = False
            continue
        if not skip:
            cleaned_lines.append(row)
    base = "\n".join(cleaned_lines).rstrip("\n")
    if msg_text is None:
        return (base + "\n") if base else ""
    block = f"{start}\n{msg_text.rstrip()}\n{end}\n"
    return (base + "\n\n" + block) if base else block


def apply_server_message(cfg):
    """Apply centralized welcome message safely across supported mechanisms."""
    enabled = bool(cfg.get("enabled")) and bool((cfg.get("message") or "").strip())
    msg = (cfg.get("message") or "").rstrip()
    ssh_mode = cfg.get("ssh_mode", "motd")

    if DRY_RUN:
        dry_banner([
            f"Write {MSG_CONFIG} and {MSG_FILE}",
            f"SSH MOTD ({MOTD_FILE}): {'apply block' if (enabled and ssh_mode in ('motd', 'both')) else 'remove block'}",
            f"SSH Banner ({SSH_BANNER_CONF}): {'enable' if (enabled and ssh_mode in ('banner', 'both')) else 'disable'} + sshd -t",
            "Proxy protocols (VLESS/Trojan/VMess/SS): config export comment/note only (no wire MOTD)",
        ])
        return False, "DRY_RUN_SIMULATED"

    if not ensure_dirs():
        return False, f"Cannot write {HOME_DIR}"

    ok_cfg, err_cfg = atomic_write(MSG_CONFIG, json.dumps(cfg, indent=2), mode=0o600)
    if not ok_cfg:
        return False, f"Cannot save message config: {err_cfg}"
    atomic_write(MSG_FILE, (msg + "\n") if enabled else "", mode=0o644)

    # 1. SSH MOTD (post-authentication for interactive SSH sessions)
    want_motd = enabled and ssh_mode in ("motd", "both")
    new_motd = _render_motd_block(msg if want_motd else None)
    ok_motd, err_motd = atomic_write(MOTD_FILE, new_motd, mode=0o644)
    if not ok_motd:
        return False, f"Saved config, but failed updating {MOTD_FILE}: {err_motd}"

    # 2. SSH Banner (shown on all SSH connections including ssh -N tunnels)
    want_banner = enabled and ssh_mode in ("banner", "both")
    if want_banner:
        ok_b, err_b = atomic_write(SSH_BANNER_FILE, msg + "\n", mode=0o644)
        if not ok_b:
            return False, f"Failed writing {SSH_BANNER_FILE}: {err_b}"
        if os.path.isdir("/etc/ssh/sshd_config.d"):
            ok_c, err_c = atomic_write(SSH_BANNER_CONF, f"Banner {SSH_BANNER_FILE}\n", mode=0o644)
            if not ok_c:
                return False, f"Failed writing {SSH_BANNER_CONF}: {err_c}"
            ok_sshd, err_sshd = sshd_config_ok()
            if not ok_sshd:
                try:
                    os.remove(SSH_BANNER_CONF)
                except OSError:
                    pass
                return False, f"sshd -t rejected banner config (reverted): {err_sshd}"
            ssh_unit, st = first_unit(("ssh", "sshd"))
            if st == "active":
                act(["systemctl", "reload", ssh_unit + ".service"])
    else:
        if os.path.exists(SSH_BANNER_CONF):
            try:
                os.remove(SSH_BANNER_CONF)
                ssh_unit, st = first_unit(("ssh", "sshd"))
                if st == "active":
                    ok_sshd, _ = sshd_config_ok()
                    if ok_sshd:
                        act(["systemctl", "reload", ssh_unit + ".service"])
            except OSError:
                pass

    audit("server-message", f"enabled={enabled} ssh_mode={ssh_mode}")
    return True, "Applied."


def read_multiline_message():
    print(" Enter your multiline server message below.")
    print(f" {DIM}Finish by entering a single dot '.' on its own line (or Ctrl+D).{RESET}")
    print(f" {DIM}Empty input cancels without changing the message.{RESET}\n")
    lines = []
    while True:
        try:
            row = input()
        except EOFError:
            break
        if row == ".":
            break
        lines.append(row)
    text = "\n".join(lines).strip("\n")
    return text if text.strip() else None


def show_message_compatibility():
    header("WELCOME MESSAGE — PROTOCOL COMPATIBILITY")
    print(f" {'PROTOCOL':<16} {'SUPPORTED?':<16} DELIVERY MECHANISM & HONEST LIMITATION")
    line("─")
    rows = [
        ("SSH (Interactive)", GREEN + "Yes (Post-Auth)" + RESET, "/etc/motd via PAM/sshd PrintMotd after successful login"),
        ("SSH (-N Tunnel)", YELLOW + "Banner (Pre-Auth)" + RESET, "sshd Banner directive (ssh -N opens no PTY, so MOTD does not run)"),
        ("VLESS", RED + "Not in-band" + RESET, "Wire protocol has no server welcome-message frame; exported in client note"),
        ("VMess", RED + "Not in-band" + RESET, "Wire protocol has no server welcome-message frame; exported in client note"),
        ("Trojan", RED + "Not in-band" + RESET, "Wire protocol has no server welcome-message frame; exported in client note"),
        ("Shadowsocks", RED + "Not in-band" + RESET, "Wire protocol has no server welcome-message frame; exported in client note"),
    ]
    for p, sup, desc in rows:
        print(f" {p:<16} {sup:<25} {desc}")
    line()
    print(f" {DIM}Proxy client configs generated by VELTRIX attach the message only as a non-secret{RESET}")
    print(f" {DIM}comment/note header when enabled — existing proxy connections are never disrupted.{RESET}")
    pause()


def server_message_menu():
    while True:
        header("CENTRALIZED SERVER WELCOME MESSAGE")
        cfg = load_message_config()
        st = GREEN + "ENABLED" + RESET if cfg.get("enabled") else YELLOW + "DISABLED" + RESET
        print(f" Status: {st} | SSH delivery: {BOLD}{cfg.get('ssh_mode', 'motd')}{RESET} | "
              f"Proxy export note: {'Yes' if cfg.get('include_in_proxy_remark') else 'No'}")
        print(f" Last updated: {cfg.get('updated_at') or 'never'}")
        line()
        print(f" {BOLD}Current Message:{RESET}")
        if cfg.get("message"):
            for r in cfg["message"].splitlines():
                print(f"   {CYAN}{r}{RESET}")
        else:
            print(f"   {DIM}(no message configured){RESET}")
        line()
        print(" 1. Set new server message (multiline)")
        print(" 2. Edit / append to server message")
        print(" 3. Preview message & delivery behavior")
        print(" 4. Enable / Disable message")
        print(" 5. Set SSH delivery mode (MOTD post-auth / Banner all-clients / Both)")
        print(" 6. Toggle proxy config export note")
        print(" 7. Protocol compatibility details")
        print(" 8. Clear / reset message")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "3":
            header("SERVER MESSAGE PREVIEW")
            if not cfg.get("message"):
                print(" (no message set)")
            else:
                line("═")
                print(cfg["message"])
                line("═")
                print(f"\n Enabled: {cfg.get('enabled')} | SSH Mode: {cfg.get('ssh_mode')}")
            pause()
            continue
        if choice == "7":
            show_message_compatibility()
            continue
        if not need_root():
            continue
        if choice == "1":
            text = read_multiline_message()
            if not text:
                fail("Cancelled (empty message).")
                continue
            cfg["message"] = text
            cfg["enabled"] = True
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        elif choice == "2":
            if not cfg.get("message"):
                text = read_multiline_message()
            else:
                print(f"\n 1. Replace entire message\n 2. Append lines to existing message")
                sub = input("Select: ").strip()
                if sub == "1":
                    text = read_multiline_message()
                elif sub == "2":
                    extra = read_multiline_message()
                    text = (cfg["message"].rstrip() + "\n" + extra) if extra else None
                else:
                    continue
            if not text:
                fail("Cancelled.")
                continue
            cfg["message"] = text
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        elif choice == "4":
            if not cfg.get("message"):
                fail("Set a message first before enabling.")
                continue
            cfg["enabled"] = not cfg.get("enabled")
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        elif choice == "5":
            print("\n 1. MOTD only (/etc/motd — shown post-auth on interactive SSH logins)")
            print(" 2. Banner only (sshd Banner — shown on ALL SSH connections including -N tunnels)")
            print(" 3. Both MOTD and Banner")
            m = {"1": "motd", "2": "banner", "3": "both"}.get(input("Select: ").strip())
            if not m:
                continue
            cfg["ssh_mode"] = m
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        elif choice == "6":
            cfg["include_in_proxy_remark"] = not cfg.get("include_in_proxy_remark", True)
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        elif choice == "8":
            if not confirm("Clear and disable the server welcome message?"):
                continue
            cfg["message"] = ""
            cfg["enabled"] = False
            cfg["updated_at"] = datetime.now().isoformat(timespec="seconds")
        else:
            continue

        ok, msg = apply_server_message(cfg)
        if DRY_RUN:
            pause()
        elif ok:
            print(f"{GREEN}Server welcome message updated and applied.{RESET}")
            pause()
        else:
            fail(f"Failed applying message: {msg}")


# ───────────────────────────── Traffic Accounting & Quotas ─────────────────────────────
def _iptables_owner_supported():
    if not shutil.which("iptables"):
        return False
    rc, _, _ = run(["iptables", "-t", "mangle", "-L", "-n"], timeout=5)
    if rc != 0:
        return False
    rc2, out, _ = run(["iptables", "-t", "mangle", "-S"], timeout=5)
    return rc2 == 0 and isinstance(out, str)


def _ensure_ssh_iptables_chains(reg):
    """Ensure non-destructive mangle accounting rules exist for active SSH managed UIDs."""
    if not is_root() or DRY_RUN or not shutil.which("iptables"):
        return False, "iptables/root unavailable"
    for chain, hook in (("VELTRIX_SSH_OUT", "OUTPUT"), ("VELTRIX_SSH_IN", "INPUT")):
        rc, _, _ = run(["iptables", "-t", "mangle", "-L", chain, "-n"])
        if rc != 0:
            ok, msg = act(["iptables", "-t", "mangle", "-N", chain])
            if not ok:
                return False, f"Cannot create mangle chain {chain}: {msg}"
        rc_ref, out_hook, _ = run(["iptables", "-t", "mangle", "-S", hook])
        if rc_ref == 0 and f"-j {chain}" not in out_hook:
            act(["iptables", "-t", "mangle", "-I", hook, "1", "-j", chain])

    rc_out, cur_out, _ = run(["iptables", "-t", "mangle", "-S", "VELTRIX_SSH_OUT"])
    rc_in, cur_in, _ = run(["iptables", "-t", "mangle", "-S", "VELTRIX_SSH_IN"])
    if rc_out != 0 or rc_in != 0:
        return False, "Cannot inspect mangle chains"

    for name in ssh_accounts(reg):
        if not user_exists(name):
            continue
        uid = pwd.getpwnam(name).pw_uid
        if uid < 1000:
            continue
        mark = str(10000 + uid)
        tag = f"veltrix-uid-{uid}"
        if tag not in cur_out:
            ok, msg = act([
                "iptables", "-t", "mangle", "-A", "VELTRIX_SSH_OUT",
                "-m", "owner", "--uid-owner", str(uid),
                "-m", "comment", "--comment", tag,
                "-j", "CONNMARK", "--set-mark", mark,
            ])
            if not ok:
                return False, f"xt_owner unsupported on this kernel: {msg}"
        if tag not in cur_in:
            act([
                "iptables", "-t", "mangle", "-A", "VELTRIX_SSH_IN",
                "-m", "connmark", "--mark", mark,
                "-m", "comment", "--comment", tag,
                "-j", "RETURN",
            ])
    return True, "ok"


def _read_iptables_uid_bytes(chain):
    """Parse `iptables -t mangle -L <chain> -vnx` into {uid: bytes}."""
    rc, out, _ = run(["iptables", "-t", "mangle", "-L", chain, "-vnx"], timeout=5)
    if rc != 0:
        return {}
    totals = {}
    for row in out.splitlines():
        m = re.search(r"^\s*\d+\s+(\d+)\s+.*veltrix-uid-(\d+)", row)
        if m:
            totals[int(m.group(2))] = totals.get(int(m.group(2)), 0) + int(m.group(1))
    return totals


def _add_traffic_delta(rec, rx_delta, tx_delta):
    rx_delta = max(0, int(rx_delta))
    tx_delta = max(0, int(tx_delta))
    if rx_delta == 0 and tx_delta == 0:
        return
    rec["rx_bytes"] = int(rec.get("rx_bytes", 0) or 0) + rx_delta
    rec["tx_bytes"] = int(rec.get("tx_bytes", 0) or 0) + tx_delta
    today_k = date.today().isoformat()
    month_k = today_k[:7]
    d = rec.setdefault("daily_traffic", {}).setdefault(today_k, {"rx": 0, "tx": 0})
    d["rx"] = int(d.get("rx", 0)) + rx_delta
    d["tx"] = int(d.get("tx", 0)) + tx_delta
    m = rec.setdefault("monthly_traffic", {}).setdefault(month_k, {"rx": 0, "tx": 0})
    m["rx"] = int(m.get("rx", 0)) + rx_delta
    m["tx"] = int(m.get("tx", 0)) + tx_delta
    # prune daily buckets older than 45 days to keep accounts.json compact
    cutoff = (date.today() - timedelta(days=45)).isoformat()
    for k in [k for k in rec["daily_traffic"] if k < cutoff]:
        del rec["daily_traffic"][k]


def sync_proxy_traffic(reg):
    """Query Xray/V2Ray Stats API with -reset=true and accumulate per-account RX/TX."""
    core = detect_core()
    if not core or not core.get("bin") or core.get("service_state") != "active":
        return False, "Core service not running"
    cfg, err = load_core_config(core)
    if cfg is None:
        return False, err
    api_srv = core_api_server(cfg)
    rc, out, serr = run([core["bin"], "api", "statsquery", f"--server={api_srv}", "-reset=true"], timeout=8)
    if rc != 0 or not out:
        return False, (serr or out or "Stats API unavailable")
    try:
        payload = json.loads(out)
    except ValueError:
        return False, "Stats API returned non-JSON"

    # Build email -> account name lookup
    by_email = {}
    for name, rec in reg["accounts"].items():
        if rec.get("proto") in PROXY_PROTOS:
            email = rec.get("email") or f"{name}@veltrix-{rec['proto']}"
            by_email[email] = name

    updated = 0
    for item in payload.get("stat", []):
        metric = item.get("name", "")
        val = int(item.get("value", 0) or 0)
        if not metric.startswith("user>>>") or val <= 0:
            continue
        parts = metric.split(">>>")
        if len(parts) != 4 or parts[2] != "traffic":
            continue
        acct_name = by_email.get(parts[1])
        if not acct_name:
            continue
        rec = reg["accounts"][acct_name]
        if parts[3] == "downlink":
            _add_traffic_delta(rec, val, 0)
            updated += 1
        elif parts[3] == "uplink":
            _add_traffic_delta(rec, 0, val)
            updated += 1
    return True, f"Synced {updated} proxy metric(s)"


def sync_ssh_traffic(reg):
    """Read per-UID iptables mangle byte counters (handles reboots/counter resets cleanly)."""
    ok, msg = _ensure_ssh_iptables_chains(reg)
    if not ok:
        return False, msg
    out_bytes = _read_iptables_uid_bytes("VELTRIX_SSH_OUT")
    in_bytes = _read_iptables_uid_bytes("VELTRIX_SSH_IN")
    count = 0
    changed = False
    for name, rec in ssh_accounts(reg).items():
        if not user_exists(name):
            continue
        uid = pwd.getpwnam(name).pw_uid
        cur_tx = out_bytes.get(uid, 0)
        cur_rx = in_bytes.get(uid, 0)
        prev_tx = int(rec.get("last_ssh_tx", 0) or 0)
        prev_rx = int(rec.get("last_ssh_rx", 0) or 0)
        delta_tx = cur_tx - prev_tx if cur_tx >= prev_tx else cur_tx
        delta_rx = cur_rx - prev_rx if cur_rx >= prev_rx else cur_rx
        if cur_tx != prev_tx or cur_rx != prev_rx or delta_rx > 0 or delta_tx > 0:
            rec["last_ssh_tx"] = cur_tx
            rec["last_ssh_rx"] = cur_rx
            changed = True
        if delta_rx > 0 or delta_tx > 0:
            _add_traffic_delta(rec, delta_rx, delta_tx)
            count += 1
    return changed, f"Synced {count} SSH user(s)"


def sync_all_traffic(reg=None):
    own_reg = reg is None
    if own_reg:
        reg = load_registry()
    if DRY_RUN:
        return reg, False, "Dry-run: traffic sync skipped"
    p_ok, p_msg = sync_proxy_traffic(reg)
    s_ok, s_msg = sync_ssh_traffic(reg)
    if own_reg and (p_ok or s_ok):
        save_registry(reg)
    return reg, (p_ok or s_ok), f"Proxy: {p_msg} | SSH: {s_msg}"


def account_traffic_summary(rec):
    rx = int(rec.get("rx_bytes", 0) or 0)
    tx = int(rec.get("tx_bytes", 0) or 0)
    today_k = date.today().isoformat()
    month_k = today_k[:7]
    d = rec.get("daily_traffic", {}).get(today_k, {})
    m = rec.get("monthly_traffic", {}).get(month_k, {})
    q = int(rec.get("quota_bytes", 0) or 0)
    return {
        "rx": rx,
        "tx": tx,
        "total": rx + tx,
        "today": int(d.get("rx", 0)) + int(d.get("tx", 0)),
        "month": int(m.get("rx", 0)) + int(m.get("tx", 0)),
        "quota": q,
        "pct": ((rx + tx) / q * 100.0) if q > 0 else 0.0,
    }


def traffic_menu():
    while True:
        header("TRAFFIC & QUOTA MANAGEMENT")
        reg = load_registry()
        if is_root() and not DRY_RUN:
            reg, _, sync_note = sync_all_traffic(reg)
            save_registry(reg)
        else:
            sync_note = "Read-only view (run as root to poll live kernel/API counters)"
        print(f" Server Today:  {traffic_usage('d')}")
        print(f" Server Month:  {traffic_usage('m')}")
        print(f" Server Hour:   {traffic_usage('h')}")
        print(f" {DIM}Sync status: {sync_note}{RESET}")
        line()
        print(f" {'ACCOUNT':<16} {'PROTO':<11} {'DOWN':>9} {'UP':>9} {'TODAY':>9} {'MONTH':>9} {'QUOTA':>10} {'STATUS'}")
        line("─")
        if not reg["accounts"]:
            print(" (no managed accounts)")
        for name in sorted(reg["accounts"]):
            rec = reg["accounts"][name]
            t = account_traffic_summary(rec)
            q_str = human_bytes(t["quota"]) if t["quota"] > 0 else "Unlimited"
            st = status_of(rec)
            warn = f" {YELLOW}(>80%){RESET}" if t["quota"] > 0 and 80 <= t["pct"] < 100 else ""
            print(f" {name:<16} {rec.get('proto', '?'):<11} {human_bytes(t['rx']):>9} {human_bytes(t['tx']):>9} "
                  f"{human_bytes(t['today']):>9} {human_bytes(t['month']):>9} {q_str:>10} "
                  f"{status_color(st)}{st}{RESET}{warn}")
        line()
        print(" 1. Sync counters & enforce quotas now")
        print(" 2. Set / change account traffic quota (GB)")
        print(" 3. Reset an account's traffic counter")
        print(" 4. Daily table (vnStat)   5. Monthly table (vnStat)")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "1":
            if not need_root():
                continue
            if DRY_RUN:
                dry_banner(["Poll Xray/V2Ray Stats API (-reset=true) and iptables xt_owner counters", "Enforce quota limits"])
                pause()
                continue
            reg, _, note = sync_all_traffic(reg)
            suspended = sweep_expired_and_quotas(reg)
            print(f"\n {note}")
            if suspended:
                print(f" {YELLOW}Suspended (expired/quota): {', '.join(suspended)}{RESET}")
            pause()
        elif choice == "2":
            if not need_root():
                continue
            name = input("Account username: ").strip()
            if name not in reg["accounts"]:
                fail("Account not found.")
                continue
            gb = ask_float("Quota in GB (0 = unlimited): ", 0, 0, 100000)
            if gb is None:
                pause()
                continue
            if DRY_RUN:
                dry_banner([f"Set quota_bytes for {name} to {int(gb * (1024 ** 3))} bytes ({gb} GB)"])
                pause()
                continue
            reg["accounts"][name]["quota_bytes"] = int(gb * (1024 ** 3))
            if not save_registry(reg):
                fail("Could not save registry.")
                continue
            audit("quota-set", f"{name} gb={gb}")
            print(f"{GREEN}Quota updated.{RESET}")
            pause()
        elif choice == "3":
            if not need_root():
                continue
            name = input("Account username to reset traffic: ").strip()
            if name not in reg["accounts"]:
                fail("Account not found.")
                continue
            if not confirm(f"Reset recorded upload/download counters for '{name}' to 0?"):
                continue
            if DRY_RUN:
                dry_banner([f"Reset rx_bytes/tx_bytes/daily/monthly for {name} to 0"])
                pause()
                continue
            rec = reg["accounts"][name]
            rec["rx_bytes"] = 0
            rec["tx_bytes"] = 0
            rec["daily_traffic"] = {}
            rec["monthly_traffic"] = {}
            if rec.get("status") == "SUSPENDED" and rec.get("reason") == "quota":
                if rec.get("expiry", "9999-12-31") >= date.today().isoformat():
                    ok_act, msg_act = _reactivate_account_backend(name, rec)
                    if ok_act:
                        rec["status"] = "ACTIVE"
                        rec.pop("reason", None)
                    else:
                        print(f"{YELLOW}Counters reset, but backend reactivation failed: {msg_act}{RESET}")
            if not save_registry(reg):
                fail("Registry save failed.")
                continue
            audit("traffic-reset", name)
            print(f"{GREEN}Traffic counters reset.{RESET}")
            pause()
        elif choice in ("4", "5"):
            if not shutil.which("vnstat"):
                fail("vnStat is not installed. Install it with: apt install vnstat")
                continue
            _, out, err = run(["vnstat", "-d" if choice == "4" else "-m"], timeout=10)
            print("\n" + (out or err))
            pause()


# ───────────────────────────── SSH accounts ─────────────────────────────
def gen_password(n=14):
    alphabet = string.ascii_letters + string.digits
    return "".join(secrets.choice(alphabet) for _ in range(n))


def ask_password():
    pw = getpass.getpass("Password (leave empty to auto-generate): ")
    if not pw:
        return gen_password(), True
    if getpass.getpass("Repeat password: ") != pw:
        print(f"{RED}Passwords do not match.{RESET}")
        return None, False
    if len(pw) < 8 or any(c in pw for c in ":\n\r"):
        print(f"{RED}Use at least 8 characters, without ':' or line breaks.{RESET}")
        return None, False
    return pw, False


def ssh_port():
    sshd = shutil.which("sshd") or "/usr/sbin/sshd"
    m = re.search(r"^port (\d+)", out_of([sshd, "-T"]), re.M)
    if m:
        return int(m.group(1))
    for path in ["/etc/ssh/sshd_config"] + sorted(glob.glob("/etc/ssh/sshd_config.d/*.conf")):
        m = re.search(r"^\s*Port\s+(\d+)", read_text(path), re.M)
        if m:
            return int(m.group(1))
    return 22


def server_host():
    v4, _ = local_ips()
    fqdn = socket.getfqdn()
    if "." in fqdn and not fqdn.endswith(".local"):
        return fqdn
    return public_ip() or (v4[0] if v4 else "YOUR-SERVER-IP")


def print_credentials(name, pw, expiry, quota_bytes=0):
    host, port = server_host(), ssh_port()
    q_txt = human_bytes(quota_bytes) if quota_bytes > 0 else "Unlimited"
    line()
    print(f" Host:      {host}")
    print(f" Port:      {port}")
    print(f" Username:  {name}")
    if pw:
        print(f" Password:  {BOLD}{pw}{RESET}   (shown once — not stored in VELTRIX)")
    print(f" Expires:   {expiry}")
    print(f" Quota:     {q_txt}")
    print(f" Example:   ssh -N -D 1080 -p {port} {name}@{host}")
    msg_cfg = load_message_config()
    if msg_cfg.get("enabled") and msg_cfg.get("message"):
        print(f" Welcome:   Configured (SSH mode: {msg_cfg.get('ssh_mode', 'motd')})")
    line()


def pick_account(reg, proto="ssh"):
    accts = accounts_by_proto(reg, proto)
    if not accts:
        print(f"{YELLOW}No managed {proto.upper()} accounts yet. Use 'Create account' first.{RESET}")
        return None
    name = input("Username: ").strip()
    if name not in accts:
        print(f"{RED}'{name}' is not a managed {proto.upper()} account.{RESET}")
        return None
    if proto == "ssh" and user_exists(name) and pwd.getpwnam(name).pw_uid < 1000:
        print(f"{RED}Refusing to touch a system account.{RESET}")
        return None
    return name


def kill_sessions(name):
    act(["pkill", "-KILL", "-u", name])


def print_accounts(reg, proto="ssh", detailed=False):
    accts = accounts_by_proto(reg, proto)
    sessions = ssh_sessions() if proto == "ssh" else {}
    extra = f" {'CREATED':<11} NOTE" if detailed else ""
    mid = f"{'ONLINE':>6}" if proto == "ssh" else f"{'INBOUND':<16}"
    print(f" {'USERNAME':<16} {'STATUS':<10} {'EXPIRY':<11} {'DAYS':>5} {'DOWN':>9} {'UP':>9} {mid}{extra}")
    line("─")
    if not accts:
        print(f" (no managed {proto.upper()} accounts)")
    for name in sorted(accts):
        rec = accts[name]
        st = status_of(rec)
        t = account_traffic_summary(rec)
        mid_val = f"{sessions.get(name, 0):>6}" if proto == "ssh" else f"{(rec.get('inbound_tag') or '-'):<16}"
        tail = f" {rec.get('created', ''):<11} {rec.get('note', '')}" if detailed else ""
        print(f" {name:<16} {status_color(st)}{st:<10}{RESET} {rec.get('expiry', '?'):<11} "
              f"{days_left(rec):>5} {human_bytes(t['rx']):>9} {human_bytes(t['tx']):>9} {mid_val}{tail}")
    line()


def account_table(reg, proto="ssh"):
    accts = accounts_by_proto(reg, proto)
    print(f" {'USERNAME':<16} {'STATUS':<11} {'EXPIRY':<12} {'UPLOAD':>10} {'DOWNLOAD':>10} {'QUOTA':>10}")
    line("─")
    if not accts:
        print(" (no accounts yet - choose 1. Create account)")
    for name in sorted(accts):
        rec = accts[name]
        st = status_of(rec)
        t = account_traffic_summary(rec)
        q_str = human_bytes(t["quota"]) if t["quota"] > 0 else "Unlimited"
        print(f" {name:<16} {status_color(st)}{st:<11}{RESET} {rec.get('expiry', '?'):<12} "
              f"{human_bytes(t['tx']):>10} {human_bytes(t['rx']):>10} {q_str:>10}")
    line()


def _apply_ssh_maxlimits(reg):
    """Write per-user hard maxlogins limits to /etc/security/limits.d/99-veltrix.conf."""
    if DRY_RUN or not is_root():
        return False, "skipped"
    entries = []
    for name in sorted(ssh_accounts(reg)):
        rec = reg["accounts"][name]
        mc = int(rec.get("max_conns", 0) or 0)
        if mc > 0 and user_exists(name):
            entries.append(f"{name:<32} hard    maxlogins       {mc}")
    content = "# Managed by DEIZZEN VELTRIX\n" + ("\n".join(entries) + "\n" if entries else "")
    return atomic_write(SSH_LIMITS_FILE, content, mode=0o644)


def ssh_create():
    header("CREATE SSH ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = input("Username (3-32 chars: a-z, 0-9, _ or -): ").strip()
    if not USER_RE.fullmatch(name):
        return fail("Invalid username.")
    if name in reg["accounts"] or user_exists(name):
        return fail("That username already exists in VELTRIX or on the system.")
    pw, _ = ask_password()
    if pw is None:
        return pause()
    days = ask_int("Valid for how many days [30]: ", 30, 1, 3650)
    if days is None:
        return pause()
    gb = ask_float("Traffic quota in GB [0 = unlimited]: ", 0, 0, 100000)
    if gb is None:
        return pause()
    note = input("Note (optional): ").strip()[:60]
    expiry = (date.today() + timedelta(days=days)).isoformat()
    quota_bytes = int(gb * (1024 ** 3))

    if DRY_RUN:
        act(["useradd", "-m", "-s", "/bin/false", "-e", expiry, "-c", "veltrix-ssh", name])
        act(["chpasswd"], input_text=f"{name}:***\n")
        dry_banner([
            f"Simulated SSH account '{name}' (expiry {expiry}, quota {gb} GB)",
            "Account was NOT created and no password/registry entry was written.",
        ])
        return pause()

    ok, msg = act(["useradd", "-m", "-s", "/bin/false", "-e", expiry, "-c", "veltrix-ssh", name])
    if not ok:
        return fail(f"useradd failed: {msg}")
    ok, msg = act(["chpasswd"], input_text=f"{name}:{pw}\n")
    if not ok:
        act(["userdel", "-r", name])
        return fail(f"Could not set password, system user rolled back: {msg}")
    reg["accounts"][name] = {
        "proto": "ssh", "created": date.today().isoformat(), "expiry": expiry,
        "status": "ACTIVE", "note": note, "quota_bytes": quota_bytes,
        "max_conns": 1,
        "rx_bytes": 0, "tx_bytes": 0, "daily_traffic": {}, "monthly_traffic": {},
    }
    if not save_registry(reg):
        act(["userdel", "-r", name])
        return fail("Registry save failed — Linux user creation was rolled back to keep state synchronized.")
    _apply_ssh_maxlimits(reg)
    _ensure_ssh_iptables_chains(reg)
    audit("ssh-create", f"{name} expiry={expiry}")
    print(f"\n{GREEN}SSH Account created.{RESET}")
    print_credentials(name, pw, expiry, quota_bytes)
    pause()


def ssh_list():
    header("LIST SSH ACCOUNTS")
    reg = load_registry()
    if is_root() and not DRY_RUN:
        sync_ssh_traffic(reg)
        save_registry(reg)
    print_accounts(reg, proto="ssh", detailed=True)
    pause()


def ssh_view():
    header("SSH ACCOUNT DETAILS")
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    if is_root() and not DRY_RUN:
        sync_ssh_traffic(reg)
        save_registry(reg)
    rec = reg["accounts"][name]
    st = status_of(rec)
    t = account_traffic_summary(rec)
    print(f"\n Username: {name}\n Status:   {status_color(st)}{st}{RESET}\n Created:  {rec.get('created')}")
    print(f" Expires:  {rec.get('expiry')} ({days_left(rec)} days left)\n Note:     {rec.get('note') or '-'}")
    print(f" Traffic:  Down {human_bytes(t['rx'])} | Up {human_bytes(t['tx'])} | Total {human_bytes(t['total'])}")
    print(f" Quota:    {human_bytes(t['quota']) if t['quota'] > 0 else 'Unlimited'}")
    print(f" Online:   {ssh_sessions().get(name, 0)} session(s)")
    if user_exists(name):
        print(f"\n{DIM}{out_of(['chage', '-l', name]) or 'chage info unavailable (needs root)'}{RESET}")
    else:
        print(f"\n{YELLOW}System user is missing (removed outside VELTRIX?).{RESET}")
    pause()


def set_expiry(name, expiry):
    return act(["chage", "-E", expiry, name])


def ssh_edit():
    header("EDIT SSH ACCOUNT SETTINGS")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    rec = reg["accounts"][name]
    cur_mc = int(rec.get("max_conns", 0) or 0)
    print(f"\n 1. Set expiry (days from today)   [current: {rec['expiry']}]")
    print(f" 2. Edit note                       [current: {rec.get('note') or '-'}]")
    print(f" 3. Set traffic quota (GB)          [current: {human_bytes(rec.get('quota_bytes', 0)) if rec.get('quota_bytes') else 'Unlimited'}]")
    print(f" 4. Max concurrent SSH logins       [current: {cur_mc if cur_mc > 0 else 'Unlimited'}]")
    choice = input("\nSelect: ").strip()
    if choice == "1":
        days = ask_int("New validity in days from today [30]: ", 30, 1, 3650)
        if days is None:
            return pause()
        expiry = (date.today() + timedelta(days=days)).isoformat()
        if DRY_RUN:
            set_expiry(name, expiry)
            dry_banner([f"Simulated expiry change for {name} -> {expiry}"])
            return pause()
        old_exp = rec["expiry"]
        if rec.get("status") != "SUSPENDED":
            ok, msg = set_expiry(name, expiry)
            if not ok:
                return fail(f"chage failed: {msg}")
        rec["expiry"] = expiry
        if not save_registry(reg):
            if rec.get("status") != "SUSPENDED":
                set_expiry(name, old_exp)
            return fail("Registry save failed; chage rolled back.")
    elif choice == "2":
        new_note = input("New note: ").strip()[:60]
        if DRY_RUN:
            dry_banner([f"Simulated note update for {name}"])
            return pause()
        rec["note"] = new_note
        if not save_registry(reg):
            return fail("Registry save failed.")
    elif choice == "3":
        gb = ask_float("Quota in GB (0 = unlimited): ", 0, 0, 100000)
        if gb is None:
            return pause()
        if DRY_RUN:
            dry_banner([f"Simulated quota update for {name} -> {gb} GB"])
            return pause()
        rec["quota_bytes"] = int(gb * (1024 ** 3))
        if not save_registry(reg):
            return fail("Registry save failed.")
    elif choice == "4":
        mc = ask_int("Max concurrent logins per user (0 = unlimited) [1]: ", 1, 0, 100)
        if mc is None:
            return pause()
        if DRY_RUN:
            dry_banner([f"Simulated max_conns update for {name} -> {mc}"])
            return pause()
        rec["max_conns"] = mc
        if not save_registry(reg):
            return fail("Registry save failed.")
        _apply_ssh_maxlimits(reg)
    else:
        return fail("Nothing changed.")
    audit("ssh-edit", name)
    print(f"{GREEN}Saved.{RESET}")
    pause()


def ssh_reset():
    header("RESET / ROTATE SSH CREDENTIAL")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    pw, _ = ask_password()
    if pw is None:
        return pause()
    if DRY_RUN:
        act(["chpasswd"], input_text=f"{name}:***\n")
        dry_banner([f"Simulated password rotation for '{name}'. Password was NOT changed."])
        return pause()
    ok, msg = act(["chpasswd"], input_text=f"{name}:{pw}\n")
    if not ok:
        return fail(f"Could not change password: {msg}")
    audit("ssh-reset", name)
    print(f"\n{GREEN}Password changed.{RESET}")
    print_credentials(name, pw, reg["accounts"][name]["expiry"], reg["accounts"][name].get("quota_bytes", 0))
    pause()


def activate_system(name, expiry):
    ok1, m1 = act(["usermod", "-U", name])
    ok2, m2 = set_expiry(name, expiry)
    return (ok1 and ok2), (m1 or m2)


def suspend_system(name):
    ok1, m1 = act(["usermod", "-L", name])
    ok2, m2 = act(["chage", "-E", "0", name])
    kill_sessions(name)
    return (ok1 and ok2), (m1 or m2)


def ssh_renew():
    header("RENEW SSH ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    rec = reg["accounts"][name]
    days = ask_int("Extend by how many days [30]: ", 30, 1, 3650)
    if days is None:
        return pause()
    base = max(date.today(), date.fromisoformat(rec["expiry"]))
    expiry = (base + timedelta(days=days)).isoformat()
    auto_unlock = rec.get("status") == "SUSPENDED" and rec.get("reason") == "expired"
    if DRY_RUN:
        if auto_unlock:
            activate_system(name, expiry)
        else:
            set_expiry(name, expiry)
        dry_banner([f"Simulated SSH renewal for '{name}' until {expiry}"])
        return pause()
    old_exp, old_st, old_reason = rec["expiry"], rec.get("status"), rec.get("reason")
    if rec.get("status") != "SUSPENDED" or auto_unlock:
        ok, msg = activate_system(name, expiry) if auto_unlock else set_expiry(name, expiry)
        if not ok:
            return fail(f"Renew failed: {msg}")
    if auto_unlock:
        rec["status"] = "ACTIVE"
        rec.pop("reason", None)
    rec["expiry"] = expiry
    if not save_registry(reg):
        if old_st == "SUSPENDED":
            suspend_system(name)
        else:
            set_expiry(name, old_exp)
        rec["status"] = old_st
        if old_reason:
            rec["reason"] = old_reason
        return fail("Registry save failed — system account expiry rolled back.")
    audit("ssh-renew", f"{name} -> {expiry}")
    print(f"{GREEN}Renewed until {expiry}.{RESET}")
    if rec.get("status") == "SUSPENDED":
        print(f"{YELLOW}The account is still suspended (reason: {rec.get('reason', 'manual')}) — use 'Activate account'.{RESET}")
    pause()


def ssh_suspend():
    header("SUSPEND SSH ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    if reg["accounts"][name].get("status") == "SUSPENDED":
        return fail("Already suspended.")
    if not confirm(f"Suspend '{name}' and disconnect their sessions?"):
        return fail("Cancelled.")
    if DRY_RUN:
        suspend_system(name)
        dry_banner([f"Simulated suspension of SSH user '{name}'"])
        return pause()
    ok, msg = suspend_system(name)
    if not ok:
        return fail(f"Suspend failed: {msg}")
    reg["accounts"][name].update(status="SUSPENDED", reason="manual")
    if not save_registry(reg):
        activate_system(name, reg["accounts"][name]["expiry"])
        return fail("Registry save failed — system lock rolled back.")
    audit("ssh-suspend", name)
    print(f"{GREEN}Suspended.{RESET}")
    pause()


def ssh_activate():
    header("ACTIVATE SSH ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    rec = reg["accounts"][name]
    if rec.get("status") != "SUSPENDED":
        return fail("Account is not suspended.")
    if rec["expiry"] < date.today().isoformat():
        return fail("The account has expired — renew it first.")
    q = int(rec.get("quota_bytes", 0) or 0)
    used = int(rec.get("rx_bytes", 0) or 0) + int(rec.get("tx_bytes", 0) or 0)
    if q > 0 and used >= q:
        return fail("Quota exceeded — reset traffic or raise quota before activating.")
    if DRY_RUN:
        activate_system(name, rec["expiry"])
        dry_banner([f"Simulated activation of SSH user '{name}'"])
        return pause()
    ok, msg = activate_system(name, rec["expiry"])
    if not ok:
        return fail(f"Activate failed: {msg}")
    rec["status"] = "ACTIVE"
    rec.pop("reason", None)
    if not save_registry(reg):
        suspend_system(name)
        return fail("Registry save failed — system activation rolled back.")
    audit("ssh-activate", name)
    print(f"{GREEN}Activated.{RESET}")
    pause()


def ssh_delete():
    header("DELETE SSH ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    if not confirm(f"This permanently deletes '{name}' and their home folder.", typed=name):
        return fail("Cancelled.")
    if DRY_RUN:
        kill_sessions(name)
        act(["userdel", "-r", name])
        dry_banner([f"Simulated deletion of SSH user '{name}'"])
        return pause()
    if user_exists(name):
        kill_sessions(name)
        time.sleep(0.5)
        rc_ok, msg = act(["userdel", "-r", name])
        if not rc_ok and user_exists(name):
            return fail(f"userdel failed: {msg}")
    removed = reg["accounts"].pop(name, None)
    if not save_registry(reg):
        if removed:
            reg["accounts"][name] = removed
        return fail("System user deleted, but registry save failed! Check accounts.json permissions.")
    audit("ssh-delete", name)
    print(f"{GREEN}Deleted.{RESET}")
    pause()


def ssh_client_config():
    header("GENERATE SSH CLIENT CONFIGURATION")
    reg = load_registry()
    name = pick_account(reg, "ssh")
    if not name:
        return pause()
    print()
    print_credentials(name, None, reg["accounts"][name]["expiry"], reg["accounts"][name].get("quota_bytes", 0))
    print(" Use the password you set (or run 'Reset / rotate credential' for a new one).")
    pause()


def account_menu():
    actions = [
        ("Create account", ssh_create), ("List accounts", ssh_list),
        ("View account details", ssh_view), ("Edit account settings", ssh_edit),
        ("Reset / rotate credential", ssh_reset), ("Renew account", ssh_renew),
        ("Suspend account", ssh_suspend), ("Activate account", ssh_activate),
        ("Delete account", ssh_delete), ("Generate client configuration", ssh_client_config),
    ]
    while True:
        header("SSH & CLIENT ACCOUNT MANAGEMENT")
        print(f"{BOLD}SSH ACCOUNTS{RESET}")
        reg = load_registry()
        if is_root() and not DRY_RUN:
            sync_ssh_traffic(reg)
            save_registry(reg)
        account_table(reg, "ssh")
        for i, (label, _) in enumerate(actions, 1):
            print(f" {i:>2}. {label}")
        print("\n 0. Back to main menu")
        choice = input("\nSelect an action: ").strip()
        if choice == "0":
            return
        if choice.isdigit() and 1 <= int(choice) <= len(actions):
            actions[int(choice) - 1][1]()


# ───────────────────────────── Proxy Protocol Engine (VLESS / Trojan / VMess / Shadowsocks) ─────────────────────────────
def _ss_key_bytes(method):
    return 32 if "256" in method else 16


def gen_ss_key(method):
    if method.startswith("2022-blake3-"):
        return base64.b64encode(secrets.token_bytes(_ss_key_bytes(method))).decode()
    return gen_password(20)


def _account_email(name, proto):
    return f"{name}@veltrix-{proto}"


def _build_core_client(name, rec):
    proto = rec["proto"]
    email = rec.get("email") or _account_email(name, proto)
    if proto == "vless":
        c = {"id": rec["uuid"], "email": email, "level": 0}
        if rec.get("flow"):
            c["flow"] = rec["flow"]
        return c
    if proto == "vmess":
        return {"id": rec["uuid"], "alterId": 0, "email": email, "level": 0}
    if proto == "trojan":
        return {"password": rec["password"], "email": email, "level": 0}
    if proto == "shadowsocks":
        return {"password": rec["password"], "email": email, "level": 0}
    return {}


def _sync_inbound_clients(cfg, reg, inbound_tag):
    """Synchronize an inbound's active clients from VELTRIX registry cleanly."""
    target_ib = None
    for ib in cfg.get("inbounds", []):
        if isinstance(ib, dict) and (ib.get("tag") or f"{ib.get('protocol')}-{ib.get('port')}") == inbound_tag:
            target_ib = ib
            break
    if not target_ib:
        return False, f"Inbound '{inbound_tag}' not found in core config"
    proto = (target_ib.get("protocol") or "").lower()
    settings = target_ib.setdefault("settings", {})

    active_recs = [
        (name, rec) for name, rec in sorted(reg["accounts"].items())
        if rec.get("proto") == proto
        and rec.get("inbound_tag") == inbound_tag
        and rec.get("status") != "SUSPENDED"
        and status_of(rec) == "ACTIVE"
    ]

    if proto == "shadowsocks":
        method = (settings.get("method") or "").lower()
        if method.startswith("2022-blake3-"):
            settings.pop("users", None)
            settings["clients"] = [_build_core_client(n, r) for n, r in active_recs]
            if not settings.get("password"):
                settings["password"] = gen_ss_key(method)
        else:
            # Classic AEAD single-user fallback
            if len(active_recs) > 1:
                return False, f"Classic SS cipher '{method}' supports only 1 active user per inbound port; use 2022-blake3-* or separate ports."
            settings.pop("clients", None)
            settings.pop("users", None)
            if active_recs:
                n, r = active_recs[0]
                settings["password"] = r["password"]
                settings["email"] = r.get("email") or _account_email(n, proto)
            else:
                settings["password"] = gen_password(24)
                settings["email"] = f"disabled-{inbound_tag}@veltrix"
    else:
        settings.pop("users", None)
        settings["clients"] = [_build_core_client(n, r) for n, r in active_recs]
        if proto == "vless":
            settings.setdefault("decryption", "none")
    return True, "ok"


def _apply_inbound_sync(reg, inbound_tag):
    core = detect_core()
    if not core or not core.get("bin"):
        return False, "Xray/V2Ray core is not installed."
    cfg, err = load_core_config(core)
    if cfg is None:
        return False, err
    cfg = ensure_core_skeleton(cfg)
    ok, msg = _sync_inbound_clients(cfg, reg, inbound_tag)
    if not ok:
        return False, msg
    return apply_core_config(core, cfg, restart_service=True)


def _reactivate_account_backend(name, rec):
    if rec.get("proto") == "ssh":
        if not user_exists(name):
            return False, "System user missing"
        return activate_system(name, rec["expiry"])
    return _apply_inbound_sync(load_registry_with_override(name, rec, active=True), rec.get("inbound_tag", ""))


def load_registry_with_override(name, rec, active=True):
    reg = load_registry()
    copy_rec = dict(rec)
    if active:
        copy_rec["status"] = "ACTIVE"
        copy_rec.pop("reason", None)
    else:
        copy_rec["status"] = "SUSPENDED"
    reg["accounts"][name] = copy_rec
    return reg


def _choose_inbound(proto):
    core = detect_core()
    if not core or not core.get("bin"):
        print(f"{RED}Xray/V2Ray core is not installed.{RESET}")
        print(f"Open {BOLD}[5] Core Server & Transport Management{RESET} to install and configure the core first.")
        return None, None
    cfg, err = load_core_config(core)
    if cfg is None:
        print(f"{YELLOW}{err}{RESET}")
        if confirm("Initialize base core config and create an inbound now?"):
            ib_tag = provision_inbound_wizard(default_proto=proto)
            if ib_tag:
                cfg, _ = load_core_config(core)
                ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
                return core, next((d for d in ibs if d["tag"] == ib_tag), None)
        return None, None

    ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
    if not ibs:
        print(f"{YELLOW}No {proto.upper()} inbound exists in {core['config']} yet.{RESET}")
        if confirm(f"Create a new {proto.upper()} inbound now?"):
            ib_tag = provision_inbound_wizard(default_proto=proto)
            if ib_tag:
                cfg, _ = load_core_config(core)
                ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
                return core, next((d for d in ibs if d["tag"] == ib_tag), None)
        return None, None

    if len(ibs) == 1:
        d = ibs[0]
        print(f" Using inbound: {CYAN}{d['tag']}{RESET} (port {d['port']}, {d['network']}/{d['security']})")
        return core, d

    print(f"\n Available {proto.upper()} inbounds:")
    for i, d in enumerate(ibs, 1):
        print(f"  {i}. {d['tag']}  (port {d['port']}, {d['network']}/{d['security']}, clients={len(d['clients'])})")
    pick = ask_int("Select inbound [1]: ", 1, 1, len(ibs))
    if pick is None:
        return None, None
    return core, ibs[pick - 1]


def _client_share_info(name, rec, ib_det):
    proto = rec["proto"]
    host = ib_det.get("sni") or ib_det.get("ws_host") or server_host()
    port = ib_det["port"]
    net = ib_det["network"]
    sec = ib_det["security"]
    remark = urllib.parse.quote(f"VELTRIX-{name}")

    if proto == "vless":
        params = {"type": net, "security": sec, "encryption": "none"}
        if rec.get("flow") and net == "tcp" and sec in ("tls", "reality"):
            params["flow"] = rec["flow"]
        if net == "ws":
            params["path"] = ib_det["ws_path"] or "/"
            if ib_det["ws_host"]:
                params["host"] = ib_det["ws_host"]
        if sec == "tls":
            params["sni"] = ib_det["sni"] or host
        uri = f"vless://{rec['uuid']}@{host}:{port}?{urllib.parse.urlencode(params)}#{remark}"
        return uri, {
            "protocol": "vless",
            "address": host,
            "port": port,
            "id": rec["uuid"],
            "network": net,
            "security": sec,
            "path": ib_det["ws_path"] if net == "ws" else None,
            "sni": params.get("sni"),
        }

    if proto == "trojan":
        params = {"type": net, "security": sec}
        if net == "ws":
            params["path"] = ib_det["ws_path"] or "/"
            if ib_det["ws_host"]:
                params["host"] = ib_det["ws_host"]
        if sec == "tls":
            params["sni"] = ib_det["sni"] or host
        pw_enc = urllib.parse.quote(rec["password"], safe="")
        uri = f"trojan://{pw_enc}@{host}:{port}?{urllib.parse.urlencode(params)}#{remark}"
        return uri, {
            "protocol": "trojan",
            "address": host,
            "port": port,
            "password": rec["password"],
            "network": net,
            "security": sec,
            "path": ib_det["ws_path"] if net == "ws" else None,
            "sni": params.get("sni"),
        }

    if proto == "vmess":
        vmess_obj = {
            "v": "2",
            "ps": f"VELTRIX-{name}",
            "add": host,
            "port": str(port),
            "id": rec["uuid"],
            "aid": "0",
            "scy": "auto",
            "net": net,
            "type": "none",
            "host": ib_det["ws_host"] or (ib_det["sni"] if sec == "tls" else ""),
            "path": ib_det["ws_path"] if net == "ws" else "",
            "tls": "tls" if sec == "tls" else "",
            "sni": ib_det["sni"] or (host if sec == "tls" else ""),
        }
        b64 = base64.b64encode(json.dumps(vmess_obj, separators=(",", ":")).encode()).decode()
        return f"vmess://{b64}", vmess_obj

    if proto == "shadowsocks":
        method = ib_det["method"]
        if method.startswith("2022-blake3-") and ib_det.get("server_password"):
            secret = f"{ib_det['server_password']}:{rec['password']}"
        else:
            secret = rec["password"]
        userinfo = base64.urlsafe_b64encode(f"{method}:{secret}".encode()).decode().rstrip("=")
        uri = f"ss://{userinfo}@{host}:{port}#{remark}"
        return uri, {
            "protocol": "shadowsocks",
            "address": host,
            "port": port,
            "method": method,
            "password": secret,
        }
    return "", {}


def print_proxy_credentials(name, rec, ib_det):
    uri, client_obj = _client_share_info(name, rec, ib_det)
    q_txt = human_bytes(rec.get("quota_bytes", 0)) if rec.get("quota_bytes", 0) > 0 else "Unlimited"
    line()
    print(f" Protocol:  {rec['proto'].upper()} ({ib_det['network'].upper()}/{ib_det['security'].upper()})")
    print(f" Inbound:   {ib_det['tag']}  (Port {ib_det['port']})")
    print(f" Username:  {name}  ({rec.get('email')})")
    if rec.get("uuid"):
        print(f" UUID:      {BOLD}{rec['uuid']}{RESET}")
    if rec.get("password"):
        print(f" Password:  {BOLD}{rec['password']}{RESET}")
    print(f" Expires:   {rec['expiry']} | Quota: {q_txt}")
    print(f"\n {BOLD}Share Link:{RESET}\n {CYAN}{uri}{RESET}")
    print(f"\n {BOLD}Client Parameters:{RESET}\n {DIM}{json.dumps(client_obj, indent=2)}{RESET}")
    msg_cfg = load_message_config()
    if msg_cfg.get("enabled") and msg_cfg.get("message") and msg_cfg.get("include_in_proxy_remark", True):
        print(f"\n {BOLD}Server Notice (for client note/header — proxy wire protocol has no in-band MOTD):{RESET}")
        for r in msg_cfg["message"].splitlines():
            print(f"   {YELLOW}{r}{RESET}")
    if shutil.which("qrencode"):
        rc, qr, _ = run(["qrencode", "-t", "ANSIUTF8", "-m", "1", uri], timeout=5)
        if rc == 0 and qr:
            print(f"\n{qr}")
    else:
        print(f"\n {DIM}(Install 'qrencode' to render terminal QR codes: apt install qrencode){RESET}")
    line()


def proxy_create(proto):
    header(f"CREATE {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    core, ib_det = _choose_inbound(proto)
    if not ib_det:
        return pause()

    if proto == "shadowsocks" and not ib_det["method"].startswith("2022-blake3-"):
        existing_ss = [
            n for n, r in accounts_by_proto(reg, "shadowsocks").items()
            if r.get("inbound_tag") == ib_det["tag"] and status_of(r) == "ACTIVE"
        ]
        if existing_ss:
            return fail(
                f"Inbound '{ib_det['tag']}' uses classic cipher '{ib_det['method']}' (single user per port).\n"
                f"Create a 2022-blake3-* SS inbound or another SS port inbound via Core Management [5]."
            )

    name = input("Account username (3-32 chars: a-z, 0-9, _ or -): ").strip()
    if not USER_RE.fullmatch(name):
        return fail("Invalid username.")
    if name in reg["accounts"]:
        return fail("That username already exists in VELTRIX.")
    days = ask_int("Valid for how many days [30]: ", 30, 1, 3650)
    if days is None:
        return pause()
    gb = ask_float("Traffic quota in GB [0 = unlimited]: ", 0, 0, 100000)
    if gb is None:
        return pause()
    note = input("Note (optional): ").strip()[:60]
    expiry = (date.today() + timedelta(days=days)).isoformat()
    quota_bytes = int(gb * (1024 ** 3))

    rec = {
        "proto": proto,
        "email": _account_email(name, proto),
        "inbound_tag": ib_det["tag"],
        "created": date.today().isoformat(),
        "expiry": expiry,
        "status": "ACTIVE",
        "note": note,
        "quota_bytes": quota_bytes,
        "rx_bytes": 0,
        "tx_bytes": 0,
        "daily_traffic": {},
        "monthly_traffic": {},
    }
    if proto in ("vless", "vmess"):
        uid = str(uuid_lib.uuid4())
        existing_uuids = {r.get("uuid") for r in reg["accounts"].values() if r.get("uuid")}
        while uid in existing_uuids:
            uid = str(uuid_lib.uuid4())
        rec["uuid"] = uid
    elif proto == "trojan":
        rec["password"] = gen_password(18)
    elif proto == "shadowsocks":
        rec["method"] = ib_det["method"]
        rec["password"] = gen_ss_key(ib_det["method"])

    if DRY_RUN:
        dry_banner([
            f"Simulated {proto.upper()} account '{name}' on inbound '{ib_det['tag']}' (port {ib_det['port']})",
            f"Would validate {core['config']}, restart {core['unit']}, and save {REGISTRY}",
        ])
        return pause()

    reg["accounts"][name] = rec
    cfg, err = load_core_config(core)
    if cfg is None:
        return fail(err)
    cfg = ensure_core_skeleton(cfg)
    ok_sync, msg_sync = _sync_inbound_clients(cfg, reg, ib_det["tag"])
    if not ok_sync:
        return fail(msg_sync)
    ok_cfg, msg_cfg = apply_core_config(core, cfg, restart_service=True)
    if not ok_cfg:
        return fail(msg_cfg)
    if not save_registry(reg):
        # Roll back core config to keep registry and core synchronized
        reg["accounts"].pop(name, None)
        _sync_inbound_clients(cfg, reg, ib_det["tag"])
        apply_core_config(core, cfg, restart_service=True)
        return fail("Registry save failed — core config change was rolled back.")

    audit(f"{proto}-create", f"{name} inbound={ib_det['tag']} expiry={expiry}")
    print(f"\n{GREEN}{proto.upper()} account created and deployed.{RESET}")
    print_proxy_credentials(name, rec, ib_det)
    pause()


def proxy_list(proto):
    header(f"LIST {proto.upper()} ACCOUNTS")
    reg = load_registry()
    if is_root() and not DRY_RUN:
        sync_proxy_traffic(reg)
        save_registry(reg)
    print_accounts(reg, proto=proto, detailed=True)
    pause()


def proxy_view(proto):
    header(f"{proto.upper()} ACCOUNT DETAILS")
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    if is_root() and not DRY_RUN:
        sync_proxy_traffic(reg)
        save_registry(reg)
    rec = reg["accounts"][name]
    st = status_of(rec)
    t = account_traffic_summary(rec)
    print(f"\n Username: {name} ({rec.get('email')})")
    print(f" Protocol: {proto.upper()} | Inbound: {rec.get('inbound_tag')}")
    print(" Status:   {}{}{} {}".format(status_color(st), st, RESET, f"({rec.get('reason')})" if rec.get("reason") else ""))
    print(f" Created:  {rec.get('created')} | Expires: {rec.get('expiry')} ({days_left(rec)} days left)")
    print(f" Traffic:  Down {human_bytes(t['rx'])} | Up {human_bytes(t['tx'])} | Total {human_bytes(t['total'])}")
    print(f" Today:    {human_bytes(t['today'])} | This Month: {human_bytes(t['month'])}")
    print(f" Quota:    {human_bytes(t['quota']) if t['quota'] > 0 else 'Unlimited'}")
    print(f" Note:     {rec.get('note') or '-'}")
    pause()


def proxy_edit(proto):
    header(f"EDIT {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    print(f"\n 1. Set expiry (days from today)   [current: {rec['expiry']}]")
    print(f" 2. Edit note                       [current: {rec.get('note') or '-'}]")
    print(f" 3. Set traffic quota (GB)          [current: {human_bytes(rec.get('quota_bytes', 0)) if rec.get('quota_bytes') else 'Unlimited'}]")
    choice = input("\nSelect: ").strip()
    if choice == "1":
        days = ask_int("New validity in days from today [30]: ", 30, 1, 3650)
        if days is None:
            return pause()
        expiry = (date.today() + timedelta(days=days)).isoformat()
        if DRY_RUN:
            dry_banner([f"Simulated {proto} expiry change for {name} -> {expiry}"])
            return pause()
        rec["expiry"] = expiry
    elif choice == "2":
        note = input("New note: ").strip()[:60]
        if DRY_RUN:
            dry_banner([f"Simulated note update for {name}"])
            return pause()
        rec["note"] = note
    elif choice == "3":
        gb = ask_float("Quota in GB (0 = unlimited): ", 0, 0, 100000)
        if gb is None:
            return pause()
        if DRY_RUN:
            dry_banner([f"Simulated quota update for {name} -> {gb} GB"])
            return pause()
        rec["quota_bytes"] = int(gb * (1024 ** 3))
    else:
        return fail("Nothing changed.")
    if not save_registry(reg):
        return fail("Registry save failed.")
    audit(f"{proto}-edit", name)
    print(f"{GREEN}Saved.{RESET}")
    pause()


def proxy_reset(proto):
    header(f"ROTATE {proto.upper()} CREDENTIAL")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    core = detect_core()
    if not core:
        return fail("Xray/V2Ray core not installed.")
    cfg, err = load_core_config(core)
    if cfg is None:
        return fail(err)
    ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
    ib_det = next((d for d in ibs if d["tag"] == rec.get("inbound_tag")), None)
    if not ib_det:
        return fail(f"Configured inbound '{rec.get('inbound_tag')}' no longer exists in {core['config']}.")

    if DRY_RUN:
        dry_banner([f"Simulated credential rotation for {proto} account '{name}'", f"Would update {core['config']} and restart {core['unit']}"])
        return pause()

    old_uuid, old_pw = rec.get("uuid"), rec.get("password")
    if proto in ("vless", "vmess"):
        rec["uuid"] = str(uuid_lib.uuid4())
    elif proto == "trojan":
        rec["password"] = gen_password(18)
    elif proto == "shadowsocks":
        rec["password"] = gen_ss_key(ib_det["method"])

    ok, msg = _apply_inbound_sync(reg, ib_det["tag"])
    if not ok:
        if old_uuid:
            rec["uuid"] = old_uuid
        if old_pw:
            rec["password"] = old_pw
        return fail(msg)
    if not save_registry(reg):
        if old_uuid:
            rec["uuid"] = old_uuid
        if old_pw:
            rec["password"] = old_pw
        _apply_inbound_sync(reg, ib_det["tag"])
        return fail("Registry save failed — core credential rotation rolled back.")

    audit(f"{proto}-reset", name)
    print(f"\n{GREEN}Credential rotated and applied.{RESET}")
    print_proxy_credentials(name, rec, ib_det)
    pause()


def proxy_renew(proto):
    header(f"RENEW {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    days = ask_int("Extend by how many days [30]: ", 30, 1, 3650)
    if days is None:
        return pause()
    base = max(date.today(), date.fromisoformat(rec["expiry"]))
    expiry = (base + timedelta(days=days)).isoformat()
    auto_unlock = rec.get("status") == "SUSPENDED" and rec.get("reason") == "expired"
    if DRY_RUN:
        dry_banner([f"Simulated renewal of {proto} account '{name}' until {expiry}"])
        return pause()

    old_exp, old_st, old_reason = rec["expiry"], rec.get("status"), rec.get("reason")
    rec["expiry"] = expiry
    if auto_unlock:
        rec["status"] = "ACTIVE"
        rec.pop("reason", None)
        ok, msg = _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
        if not ok:
            rec["expiry"], rec["status"] = old_exp, old_st
            if old_reason:
                rec["reason"] = old_reason
            return fail(f"Core sync failed: {msg}")
    if not save_registry(reg):
        rec["expiry"], rec["status"] = old_exp, old_st
        if old_reason:
            rec["reason"] = old_reason
        if auto_unlock:
            _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
        return fail("Registry save failed — changes rolled back.")
    audit(f"{proto}-renew", f"{name} -> {expiry}")
    print(f"{GREEN}Renewed until {expiry}.{RESET}")
    pause()


def proxy_suspend(proto):
    header(f"SUSPEND {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    if rec.get("status") == "SUSPENDED":
        return fail("Already suspended.")
    if not confirm(f"Suspend {proto.upper()} user '{name}' and remove from live core config?"):
        return fail("Cancelled.")
    if DRY_RUN:
        dry_banner([f"Simulated suspension of {proto} account '{name}' and removal from core config"])
        return pause()

    rec["status"] = "SUSPENDED"
    rec["reason"] = "manual"
    ok, msg = _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
    if not ok:
        rec["status"] = "ACTIVE"
        rec.pop("reason", None)
        return fail(f"Failed updating core config: {msg}")
    if not save_registry(reg):
        rec["status"] = "ACTIVE"
        rec.pop("reason", None)
        _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
        return fail("Registry save failed — suspension rolled back.")
    audit(f"{proto}-suspend", name)
    print(f"{GREEN}Suspended and removed from live core.{RESET}")
    pause()


def proxy_activate(proto):
    header(f"ACTIVATE {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    if rec.get("status") != "SUSPENDED":
        return fail("Account is not suspended.")
    if rec["expiry"] < date.today().isoformat():
        return fail("Account has expired — renew it first.")
    q = int(rec.get("quota_bytes", 0) or 0)
    used = int(rec.get("rx_bytes", 0) or 0) + int(rec.get("tx_bytes", 0) or 0)
    if q > 0 and used >= q:
        return fail("Quota exceeded — reset traffic or raise quota before activating.")
    if DRY_RUN:
        dry_banner([f"Simulated activation of {proto} account '{name}' and deployment to core config"])
        return pause()

    old_reason = rec.get("reason")
    rec["status"] = "ACTIVE"
    rec.pop("reason", None)
    ok, msg = _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
    if not ok:
        rec["status"] = "SUSPENDED"
        if old_reason:
            rec["reason"] = old_reason
        return fail(f"Core sync failed: {msg}")
    if not save_registry(reg):
        rec["status"] = "SUSPENDED"
        if old_reason:
            rec["reason"] = old_reason
        _apply_inbound_sync(reg, rec.get("inbound_tag", ""))
        return fail("Registry save failed — activation rolled back.")
    audit(f"{proto}-activate", name)
    print(f"{GREEN}Activated and deployed.{RESET}")
    pause()


def proxy_delete(proto):
    header(f"DELETE {proto.upper()} ACCOUNT")
    if not need_root():
        return
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    if not confirm(f"Permanently delete {proto.upper()} account '{name}'?", typed=name):
        return fail("Cancelled.")
    if DRY_RUN:
        dry_banner([f"Simulated deletion of {proto} account '{name}' from core config and registry"])
        return pause()

    removed = reg["accounts"].pop(name)
    ok, msg = _apply_inbound_sync(reg, removed.get("inbound_tag", ""))
    if not ok:
        print(f"{YELLOW}Warning: core inbound sync reported '{msg}' (inbound may have been removed manually).{RESET}")
    if not save_registry(reg):
        reg["accounts"][name] = removed
        _apply_inbound_sync(reg, removed.get("inbound_tag", ""))
        return fail("Registry save failed — account restored.")
    audit(f"{proto}-delete", name)
    print(f"{GREEN}Deleted.{RESET}")
    pause()


def proxy_client_config(proto):
    header(f"GENERATE {proto.upper()} CLIENT CONFIGURATION")
    reg = load_registry()
    name = pick_account(reg, proto)
    if not name:
        return pause()
    rec = reg["accounts"][name]
    core = detect_core()
    if not core:
        return fail("Xray/V2Ray core not installed.")
    cfg, err = load_core_config(core)
    if cfg is None:
        return fail(err)
    ibs = [inbound_details(ib) for ib in core_inbounds(cfg, proto)]
    ib_det = next((d for d in ibs if d["tag"] == rec.get("inbound_tag")), None)
    if not ib_det:
        return fail(f"Inbound '{rec.get('inbound_tag')}' not found in {core['config']}.")
    print_proxy_credentials(name, rec, ib_det)
    pause()


def proxy_menu(proto):
    title = proto.upper()
    actions = [
        ("Create account", lambda: proxy_create(proto)),
        ("List accounts", lambda: proxy_list(proto)),
        ("View account details", lambda: proxy_view(proto)),
        ("Edit account settings", lambda: proxy_edit(proto)),
        ("Reset / rotate credential", lambda: proxy_reset(proto)),
        ("Renew account", lambda: proxy_renew(proto)),
        ("Suspend account", lambda: proxy_suspend(proto)),
        ("Activate account", lambda: proxy_activate(proto)),
        ("Delete account", lambda: proxy_delete(proto)),
        ("Generate client configuration & QR", lambda: proxy_client_config(proto)),
    ]
    while True:
        header(f"{title} ACCOUNT MANAGEMENT")
        reg = load_registry()
        if is_root() and not DRY_RUN:
            sync_proxy_traffic(reg)
            save_registry(reg)
        account_table(reg, proto)
        for i, (label, _) in enumerate(actions, 1):
            print(f" {i:>2}. {label}")
        print("\n 0. Back")
        choice = input("\nSelect an action: ").strip()
        if choice == "0":
            return
        if choice.isdigit() and 1 <= int(choice) <= len(actions):
            actions[int(choice) - 1][1]()


# ───────────────────────────── Core, Transport & SSL Management ─────────────────────────────
def list_tls_certs():
    certs = []
    for base in ("/etc/letsencrypt/live", CERT_DIR):
        if os.path.isdir(base):
            for name in sorted(os.listdir(base)):
                d = os.path.join(base, name)
                if not os.path.isdir(d):
                    continue
                for cert_f, key_f in (("fullchain.pem", "privkey.pem"), ("cert.pem", "key.pem")):
                    cp, kp = os.path.join(d, cert_f), os.path.join(d, key_f)
                    if os.path.exists(cp) and os.path.exists(kp):
                        exp = out_of(["openssl", "x509", "-in", cp, "-noout", "-enddate"])
                        certs.append((name, cp, kp, exp.replace("notAfter=", "")))
                        break
    return certs


def generate_self_signed_cert(domain_or_ip):
    if not shutil.which("openssl"):
        return None, None, "openssl not installed"
    if not re.fullmatch(r"[A-Za-z0-9._:-]+", domain_or_ip):
        return None, None, "Invalid domain/IP name"
    target_dir = os.path.join(CERT_DIR, domain_or_ip)
    cp = os.path.join(target_dir, "cert.pem")
    kp = os.path.join(target_dir, "key.pem")
    if DRY_RUN:
        act(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "365",
             "-keyout", kp, "-out", cp, "-subj", f"/CN={domain_or_ip}"])
        return cp, kp, "DRY_RUN_SIMULATED"
    os.makedirs(target_dir, mode=0o755, exist_ok=True)
    ok, msg = act([
        "openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "365",
        "-keyout", kp, "-out", cp, "-subj", f"/CN={domain_or_ip}",
        "-addext", f"subjectAltName=DNS:{domain_or_ip}" if not _is_ip(domain_or_ip) else f"subjectAltName=IP:{domain_or_ip}",
    ], timeout=20)
    if not ok:
        return None, None, msg
    os.chmod(cp, 0o644)
    os.chmod(kp, 0o600)
    audit("ssl-selfsigned", domain_or_ip)
    return cp, kp, ""


def _is_ip(val):
    try:
        ipaddress.ip_address(val)
        return True
    except ValueError:
        return False


def ssl_menu():
    while True:
        header("SSL / TLS CERTIFICATE MANAGEMENT")
        certs = list_tls_certs()
        print(f" Certbot installed: {'Yes' if shutil.which('certbot') else 'No'}")
        print(f" OpenSSL installed: {'Yes' if shutil.which('openssl') else 'No'}")
        line()
        print(f" {'NAME / DOMAIN':<24} {'EXPIRES':<26} CERT PATH")
        line("─")
        if not certs:
            print(" (no Let's Encrypt or VELTRIX certificates found)")
        for name, cp, _, exp in certs:
            print(f" {name:<24} {exp:<26} {cp}")
        line()
        print(" 1. Generate self-signed TLS certificate (OpenSSL — works immediately for IP/domain)")
        print(" 2. Request Let's Encrypt certificate (Certbot standalone — requires domain + port 80 free)")
        print(" 3. Renew Let's Encrypt certificates")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if not need_root():
            continue
        if choice == "1":
            dom = input(f"Domain or IP [{server_host()}]: ").strip() or server_host()
            cp, kp, err = generate_self_signed_cert(dom)
            if DRY_RUN:
                dry_banner([f"Simulated self-signed cert generation for {dom}"])
                pause()
            elif cp:
                print(f"{GREEN}Certificate generated:{RESET}\n  Cert: {cp}\n  Key:  {kp}")
                pause()
            else:
                fail(f"Failed: {err}")
        elif choice == "2":
            if not shutil.which("certbot"):
                fail("certbot is not installed. Install with: apt install certbot")
                continue
            dom = input("Domain name (must point to this VPS IP): ").strip()
            email = input("Email for renewal notices: ").strip()
            if not dom or not email or " " in dom:
                fail("Valid domain and email required.")
                continue
            if DRY_RUN:
                act(["certbot", "certonly", "--standalone", "-d", dom, "--non-interactive", "--agree-tos", "-m", email])
                dry_banner([f"Simulated Let's Encrypt issuance for {dom}"])
                pause()
                continue
            ok, msg = act(["certbot", "certonly", "--standalone", "-d", dom, "--non-interactive", "--agree-tos", "-m", email], timeout=120)
            if ok:
                audit("ssl-certbot", dom)
                print(f"{GREEN}Certificate issued for {dom}.{RESET}")
                pause()
            else:
                fail(f"Certbot failed: {msg}")
        elif choice == "3":
            if not shutil.which("certbot"):
                fail("certbot is not installed.")
                continue
            if DRY_RUN:
                act(["certbot", "renew", "--dry-run"])
                dry_banner(["Simulated certbot renew"])
                pause()
                continue
            ok, msg = act(["certbot", "renew"], timeout=120)
            print(f"{GREEN}Renewal output:{RESET}\n{msg}" if ok else f"{RED}Renewal failed: {msg}{RESET}")
            pause()


def _pick_tls_cert():
    certs = list_tls_certs()
    print("\n TLS Certificate Options:")
    for i, (name, cp, kp, exp) in enumerate(certs, 1):
        print(f"  {i}. Existing cert: {name} ({exp})")
    print(f"  {len(certs) + 1}. Generate new self-signed cert now (OpenSSL)")
    print(f"  {len(certs) + 2}. Enter custom cert/key paths")
    pick = ask_int("Select: ", len(certs) + 1 if not certs else 1, 1, len(certs) + 2)
    if pick is None:
        return None, None, ""
    if 1 <= pick <= len(certs):
        name, cp, kp, _ = certs[pick - 1]
        return cp, kp, name
    if pick == len(certs) + 1:
        dom = input(f"Common Name / SNI [{server_host()}]: ").strip() or server_host()
        cp, kp, err = generate_self_signed_cert(dom)
        if not cp and not DRY_RUN:
            print(f"{RED}{err}{RESET}")
            return None, None, ""
        return cp or f"{CERT_DIR}/{dom}/cert.pem", kp or f"{CERT_DIR}/{dom}/key.pem", dom
    cp = input("Fullchain certificate path: ").strip()
    kp = input("Private key path: ").strip()
    sni = input(f"SNI / Domain [{server_host()}]: ").strip() or server_host()
    if not (os.path.exists(cp) and os.path.exists(kp)):
        print(f"{RED}Certificate or key file does not exist.{RESET}")
        return None, None, ""
    return cp, kp, sni


def provision_inbound_wizard(default_proto=None):
    header("CONFIGURE PROTOCOL INBOUND & TRANSPORT")
    if not need_root():
        return None
    core = detect_core()
    if not core or not core.get("bin"):
        fail("Install Xray/V2Ray core first (via Core Server Management).")
        return None

    protos = ["vless", "trojan", "vmess", "shadowsocks"]
    if default_proto in protos:
        proto = default_proto
        print(f" Protocol: {CYAN}{proto.upper()}{RESET}")
    else:
        for i, p in enumerate(protos, 1):
            print(f"  {i}. {p.upper()}")
        p_idx = ask_int("Protocol [1]: ", 1, 1, len(protos))
        if p_idx is None:
            pause()
            return None
        proto = protos[p_idx - 1]

    default_ports = {"vless": 443, "trojan": 8443, "vmess": 10001, "shadowsocks": 8388}
    used_ports, _ports_ok = listening_ports()
    cfg, _ = load_core_config(core)
    cfg = ensure_core_skeleton(cfg or {})
    cfg_ports = {ib.get("port") for ib in cfg.get("inbounds", []) if isinstance(ib, dict)}
    sug_port = default_ports[proto]
    while sug_port in used_ports or sug_port in cfg_ports:
        sug_port += 1

    port = ask_int(f"Listening port [{sug_port}]: ", sug_port, 1, 65535)
    if port is None:
        pause()
        return None
    if port in cfg_ports:
        fail(f"Port {port} is already configured in {core['config']}.")
        return None
    if port in used_ports:
        if not confirm(f"Port {port} is currently in use on the server. Continue anyway?"):
            return None

    if proto == "shadowsocks":
        print("\n Cipher Options:\n  1. 2022-blake3-aes-128-gcm (Recommended: multi-user)\n  2. 2022-blake3-aes-256-gcm (multi-user)\n  3. aes-256-gcm (classic single-user)")
        m_pick = input("Select [1]: ").strip() or "1"
        method = {"1": "2022-blake3-aes-128-gcm", "2": "2022-blake3-aes-256-gcm", "3": "aes-256-gcm"}.get(m_pick)
        if not method:
            fail("Invalid cipher.")
            return None
        tag = f"veltrix-ss-{port}"
        ib = {
            "tag": tag,
            "listen": "0.0.0.0",
            "port": port,
            "protocol": "shadowsocks",
            "settings": {
                "method": method,
                "password": gen_ss_key(method),
                "network": "tcp,udp",
                "clients": [] if method.startswith("2022-blake3-") else None,
            },
        }
        if ib["settings"]["clients"] is None:
            del ib["settings"]["clients"]
            ib["settings"]["email"] = f"init-{tag}@veltrix"
    else:
        print("\n Transport:\n  1. TCP\n  2. WebSocket (WS)")
        t_pick = input("Select [2]: ").strip() or "2"
        net = {"1": "tcp", "2": "ws"}.get(t_pick)
        if not net:
            fail("Invalid transport.")
            return None

        print("\n Security:\n  1. TLS (encrypted — required for Trojan / public WS)\n  2. None (plain — typically behind Nginx reverse proxy on 127.0.0.1)")
        sec_def = "1" if proto == "trojan" else "2"
        s_pick = input(f"Select [{sec_def}]: ").strip() or sec_def
        sec = {"1": "tls", "2": "none"}.get(s_pick)
        if not sec:
            fail("Invalid security.")
            return None

        listen_ip = "0.0.0.0"
        ws_path = f"/{proto}-ws"
        ws_host = ""
        stream = {"network": net, "security": sec}
        if net == "ws":
            ws_path = input(f"WebSocket path [{ws_path}]: ").strip() or ws_path
            if not ws_path.startswith("/"):
                ws_path = "/" + ws_path
            ws_host = input("WebSocket Host header (optional, Enter for none): ").strip()
            ws_cfg = {"path": ws_path}
            if ws_host:
                ws_cfg["host"] = ws_host
            stream["wsSettings"] = ws_cfg
            if sec == "none" and confirm("Bind WS inbound to 127.0.0.1 only (for Nginx/Caddy reverse proxy)?"):
                listen_ip = "127.0.0.1"

        if sec == "tls":
            cp, kp, sni = _pick_tls_cert()
            if not cp:
                pause()
                return None
            stream["tlsSettings"] = {
                "serverName": sni,
                "certificates": [{"certificateFile": cp, "keyFile": kp}],
            }

        tag = f"veltrix-{proto}-{net}-{port}"
        settings = {"clients": []}
        if proto == "vless":
            settings["decryption"] = "none"
        ib = {
            "tag": tag,
            "listen": listen_ip,
            "port": port,
            "protocol": proto,
            "settings": settings,
            "streamSettings": stream,
        }

    cfg["inbounds"].append(ib)
    if DRY_RUN:
        dry_banner([f"Would add inbound '{tag}' ({proto} port {port}) to {core['config']} and restart {core['unit']}"])
        pause()
        return None

    ok, msg = apply_core_config(core, cfg, restart_service=True)
    if not ok:
        fail(f"Failed applying inbound: {msg}")
        return None
    audit("inbound-add", f"{tag} proto={proto} port={port}")
    print(f"\n{GREEN}Inbound '{tag}' validated and active on port {port}.{RESET}")
    if ib.get("listen") == "127.0.0.1" and net == "ws":
        print(f"\n {BOLD}Nginx Reverse Proxy Snippet (proxy port 443 -> 127.0.0.1:{port}):{RESET}")
        print(f"{DIM} location {ws_path} {{\n   proxy_redirect off;\n   proxy_pass http://127.0.0.1:{port};\n   proxy_http_version 1.1;\n   proxy_set_header Upgrade $http_upgrade;\n   proxy_set_header Connection \"upgrade\";\n   proxy_set_header Host $host;\n }}{RESET}")
    pause()
    return tag


def install_xray_core():
    header("INSTALL / UPDATE XRAY CORE")
    if not need_root():
        return
    if not shutil.which("curl") or not shutil.which("unzip"):
        return fail("Required tools missing: install 'curl' and 'unzip' first (apt update && apt install -y curl unzip).")
    print(" This downloads and runs the official XTLS/Xray-install script (v2ray-compatible core):")
    print(f" {CYAN}https://github.com/XTLS/Xray-install/raw/main/install-release.sh{RESET}\n")
    if not confirm("Proceed with installing/updating Xray-core?"):
        return
    if DRY_RUN:
        act(["bash", "-c", "curl -fsSL https://github.com/XTLS/Xray-install/raw/main/install-release.sh | bash -s -- install"])
        dry_banner(["Simulated Xray-core installation"])
        return pause()
    rc, script_txt, err = run(["curl", "-fsSL", "https://github.com/XTLS/Xray-install/raw/main/install-release.sh"], timeout=30)
    if rc != 0 or not script_txt:
        return fail(f"Could not download Xray installer: {err}")
    tmp_sh = "/tmp/veltrix-xray-install.sh"
    ok_w, err_w = atomic_write(tmp_sh, script_txt, mode=0o700)
    if not ok_w:
        return fail(err_w)
    try:
        p = subprocess.run(["bash", tmp_sh, "install"], timeout=180)
        if p.returncode != 0:
            return fail(f"Xray installer exited with code {p.returncode}")
    finally:
        try:
            os.remove(tmp_sh)
        except OSError:
            pass

    _unit_cache.clear()
    core = detect_core()
    if not core or not core.get("bin"):
        return fail("Installation finished, but xray binary was not detected.")
    cfg, _ = load_core_config(core)
    cfg = ensure_core_skeleton(cfg or {})
    ok, msg = apply_core_config(core, cfg, restart_service=True)
    if not ok:
        return fail(f"Core installed, but base config setup failed: {msg}")
    audit("core-install", core["version"])
    print(f"{GREEN}Xray core installed and base Stats API config verified.{RESET}")
    pause()


def core_menu():
    while True:
        header("CORE SERVER & TRANSPORT MANAGEMENT")
        core = detect_core()
        if core:
            print(f" Detected Core:   {CYAN}{core['kind'].upper()}{RESET}  ({core['version'] or 'unknown version'})")
            print(f" Binary:          {core['bin'] or 'missing'}")
            print(f" Config File:     {core['config']}")
            print(f" Service Status:  {state_color(core['service_state'])}{core['service_state']}{RESET}")
            cfg, err = load_core_config(core)
            if cfg is not None:
                ok_v, msg_v = validate_core_config_file(core, core["config"])
                print(f" Config Check:    {GREEN + 'VALID' if ok_v else RED + 'INVALID: ' + msg_v}{RESET}")
                ibs = [inbound_details(ib) for ib in core_inbounds(cfg)]
                line()
                print(f" {'TAG':<22} {'PROTO':<12} {'PORT':<7} {'LISTEN':<15} {'TRANS':<6} {'TLS':<6} {'CLIENTS'}")
                line("─")
                if not ibs:
                    print(" (no protocol inbounds configured yet — use option 3 to add one)")
                for d in ibs:
                    print(f" {d['tag']:<22} {d['proto']:<12} {str(d['port']):<7} {d['listen']:<15} "
                          f"{d['network']:<6} {d['security']:<6} {len(d['clients'])}")
            else:
                print(f" Config Check:    {RED}{err}{RESET}")
        else:
            print(f" {YELLOW}No Xray or V2Ray core detected on this VPS.{RESET}")
        line()
        print(" 1. Install / Update Xray core (XTLS official)")
        print(" 2. Initialize / Repair base Stats API config")
        print(" 3. Add Protocol Inbound & Transport (VLESS / Trojan / VMess / Shadowsocks)")
        print(" 4. Remove an Inbound from core config")
        print(" 5. Manage VLESS Accounts")
        print(" 6. Manage Trojan Accounts")
        print(" 7. Manage VMess Accounts")
        print(" 8. Manage Shadowsocks Accounts")
        print(" 9. Validate & Restart Core Service")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "1":
            install_xray_core()
        elif choice == "2":
            if not need_root():
                continue
            if not core or not core.get("bin"):
                fail("Core not installed.")
                continue
            cfg, _ = load_core_config(core)
            cfg = ensure_core_skeleton(cfg or {})
            ok, msg = apply_core_config(core, cfg, restart_service=True)
            if DRY_RUN:
                pause()
            elif ok:
                audit("core-init", core["config"])
                print(f"{GREEN}Base config initialized & validated.{RESET}")
                pause()
            else:
                fail(msg)
        elif choice == "3":
            provision_inbound_wizard()
        elif choice == "4":
            if not need_root() or not core:
                continue
            cfg, err = load_core_config(core)
            if cfg is None:
                fail(err)
                continue
            ibs = core_inbounds(cfg)
            if not ibs:
                fail("No protocol inbounds to remove.")
                continue
            for i, ib in enumerate(ibs, 1):
                d = inbound_details(ib)
                print(f"  {i}. {d['tag']} ({d['proto']} port {d['port']})")
            pick = ask_int("Inbound number to remove (0 = cancel): ", 0, 0, len(ibs))
            if not pick:
                continue
            target_tag = inbound_details(ibs[pick - 1])["tag"]
            if not confirm(f"Remove inbound '{target_tag}' from {core['config']}?", typed=target_tag):
                continue
            cfg["inbounds"] = [ib for ib in cfg.get("inbounds", [])
                               if inbound_details(ib)["tag"] != target_tag or (ib.get("protocol") or "").lower() not in PROXY_PROTOS]
            ok, msg = apply_core_config(core, cfg, restart_service=True)
            if DRY_RUN:
                pause()
            elif ok:
                audit("inbound-remove", target_tag)
                print(f"{GREEN}Inbound removed.{RESET}")
                pause()
            else:
                fail(msg)
        elif choice == "5":
            proxy_menu("vless")
        elif choice == "6":
            proxy_menu("trojan")
        elif choice == "7":
            proxy_menu("vmess")
        elif choice == "8":
            proxy_menu("shadowsocks")
        elif choice == "9":
            if not need_root() or not core:
                continue
            ok_v, msg_v = validate_core_config_file(core, core["config"])
            if not ok_v:
                fail(f"Config validation failed — NOT restarting:\n{msg_v}")
                continue
            if DRY_RUN:
                act(["systemctl", "restart", core["unit"] + ".service"])
                dry_banner([f"Simulated restart of {core['unit']}"])
                pause()
                continue
            ok_r, msg_r = act(["systemctl", "restart", core["unit"] + ".service"])
            print(f"{GREEN}Core validated and restarted.{RESET}" if ok_r else f"{RED}Restart failed: {msg_r}{RESET}")
            pause()


# ───────────────────────────── expiry & automation ─────────────────────────────
def sweep_expired_and_quotas(reg=None):
    """Enforce expiry dates AND quota limits across SSH + all proxy protocols."""
    own_reg = reg is None
    if own_reg:
        reg = load_registry()
    if DRY_RUN:
        return []
    locked = []
    touched_inbounds = set()
    today_s = date.today().isoformat()

    for name, rec in reg["accounts"].items():
        if rec.get("status") == "SUSPENDED":
            continue
        reason = None
        if rec.get("expiry", "9999-12-31") < today_s:
            reason = "expired"
        else:
            q = int(rec.get("quota_bytes", 0) or 0)
            used = int(rec.get("rx_bytes", 0) or 0) + int(rec.get("tx_bytes", 0) or 0)
            if q > 0 and used >= q:
                reason = "quota"
        if not reason:
            continue

        if rec.get("proto") == "ssh":
            if user_exists(name):
                suspend_system(name)
            rec.update(status="SUSPENDED", reason=reason)
            locked.append(f"{name}(ssh:{reason})")
        elif rec.get("proto") in PROXY_PROTOS:
            rec.update(status="SUSPENDED", reason=reason)
            if rec.get("inbound_tag"):
                touched_inbounds.add(rec["inbound_tag"])
            locked.append(f"{name}({rec['proto']}:{reason})")

    if touched_inbounds:
        core = detect_core()
        if core and core.get("bin"):
            cfg, _ = load_core_config(core)
            if cfg is not None:
                cfg = ensure_core_skeleton(cfg)
                for tag in touched_inbounds:
                    _sync_inbound_clients(cfg, reg, tag)
                apply_core_config(core, cfg, restart_service=True)

    if locked:
        save_registry(reg)
        audit("sweep", ",".join(locked))
    elif own_reg:
        save_registry(reg)
    return locked


def sweep_expired():
    reg = load_registry()
    if is_root() and not DRY_RUN:
        sync_all_traffic(reg)
    return sweep_expired_and_quotas(reg)


def expiry_menu():
    while True:
        header("EXPIRY & SUBSCRIPTION MANAGEMENT (ALL PROTOCOLS)")
        reg = load_registry()
        accts = reg["accounts"]
        print(f" {'USERNAME':<16} {'PROTO':<11} {'STATUS':<11} {'EXPIRY':<12} {'DAYS LEFT':>9} {'REASON'}")
        line("─")
        for name in sorted(accts, key=lambda n: accts[n].get("expiry", "")):
            rec = accts[name]
            st = status_of(rec)
            print(f" {name:<16} {rec.get('proto', '?'):<11} {status_color(st)}{st:<11}{RESET} "
                  f"{rec.get('expiry', '?'):<12} {days_left(rec):>9} {rec.get('reason', '-')}")
        if not accts:
            print(" (no managed accounts)")
        line()
        print(" 1. Enforce expired & quota suspensions now (all protocols)")
        print(" 2. Renew an SSH account")
        print(" 3. Renew a VLESS / Trojan / VMess / Shadowsocks account")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "1":
            if not need_root():
                continue
            if DRY_RUN:
                dry_banner(["Would sync traffic counters and suspend all expired or over-quota accounts"])
                pause()
                continue
            locked = sweep_expired()
            print(f"{GREEN}Locked: {', '.join(locked)}{RESET}" if locked else "No expired or over-quota accounts to lock.")
            pause()
        elif choice == "2":
            ssh_renew()
        elif choice == "3":
            print(" 1. VLESS   2. Trojan   3. VMess   4. Shadowsocks")
            p = {"1": "vless", "2": "trojan", "3": "vmess", "4": "shadowsocks"}.get(input("Protocol: ").strip())
            if p:
                proxy_renew(p)


def task_manager_menu():
    while True:
        header("TASK MANAGER & CRON AUTOMATION")
        script_path = os.path.abspath(sys.argv[0])
        py_path = sys.executable or "/usr/bin/python3"
        cron_svc = first_unit(("cron", "crond"))
        print(f" Cron daemon ({cron_svc[0]}): {state_color(cron_svc[1])}{cron_svc[1]}{RESET}")
        print(f" VELTRIX cron file ({CRON_FILE}): {'INSTALLED' if os.path.exists(CRON_FILE) else 'Not installed'}")
        if os.path.exists(CRON_FILE):
            print(f"\n{DIM}{read_text(CRON_FILE)}{RESET}")
        line()
        print(" 1. Install / Update automated cron jobs (--traffic-sync every 5m, --sweep hourly, --backup daily)")
        print(" 2. Remove VELTRIX cron jobs")
        print(" 3. View active systemd timers")
        print(" 4. View top CPU processes")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "1":
            if not need_root():
                continue
            content = (
                "# Managed by DEIZZEN VELTRIX\n"
                f"*/5 * * * * root {py_path} {script_path} --traffic-sync >/dev/null 2>&1\n"
                f"17 * * * * root {py_path} {script_path} --sweep >/dev/null 2>&1\n"
                f"41 3 * * * root {py_path} {script_path} --backup >/dev/null 2>&1\n"
            )
            if DRY_RUN:
                atomic_write(CRON_FILE, content, mode=0o644)
                dry_banner([f"Simulated install of {CRON_FILE}"])
                pause()
                continue
            ok, msg = atomic_write(CRON_FILE, content, mode=0o644)
            if ok:
                audit("cron-install", CRON_FILE)
                print(f"{GREEN}Cron automation installed at {CRON_FILE}.{RESET}")
                pause()
            else:
                fail(msg)
        elif choice == "2":
            if not need_root():
                continue
            if DRY_RUN:
                dry_banner([f"Simulated removal of {CRON_FILE}"])
                pause()
                continue
            if os.path.exists(CRON_FILE):
                os.remove(CRON_FILE)
                audit("cron-remove", CRON_FILE)
                print(f"{GREEN}Removed {CRON_FILE}.{RESET}")
            else:
                print("Cron file not present.")
            pause()
        elif choice == "3":
            show_cmds("Systemd Timers", [["systemctl", "list-timers", "--all", "--no-pager"]])
        elif choice == "4":
            show_cmds("Top CPU Processes", [["ps", "-eo", "pid,user,%cpu,%mem,comm", "--sort=-%cpu", "--no-headers"]])


# ───────────────────────────── services ─────────────────────────────
SERVICES = [
    ("SSH", ("ssh", "sshd")),
    ("Xray", ("xray",)),
    ("V2Ray", ("v2ray",)),
    ("Nginx", ("nginx",)),
    ("Apache", ("apache2", "httpd")),
    ("Caddy", ("caddy",)),
    ("vnStat", ("vnstat", "vnstatd")),
    ("Fail2ban", ("fail2ban",)),
    ("UFW", ("ufw",)),
    ("Cron", ("cron", "crond")),
]


def service_health():
    header("SERVICE HEALTH")
    for label, units in SERVICES:
        unit, state = first_unit(units)
        print(f" {label:<12} {state_color(state)}{state:<14}{RESET} {DIM}{unit}{RESET}")
    failed = out_of(["systemctl", "--failed", "--no-legend", "--plain"])
    line()
    print(f" Failed units:\n{failed or ' none'}")
    pause()


def sshd_config_ok():
    sshd = shutil.which("sshd") or "/usr/sbin/sshd"
    rc, _, err = run([sshd, "-T"])
    if rc == 127:
        return True, "sshd not found - test skipped"
    return rc == 0, err


def service_control():
    while True:
        header("SERVICE CONTROL")
        resolved = []
        for i, (label, units) in enumerate(SERVICES, 1):
            unit, state = first_unit(units)
            resolved.append((label, unit, state))
            print(f" {i:>2}. {label:<12} {state_color(state)}{state}{RESET}")
        print("\n  0. Back")
        choice = input("\nSelect a service: ").strip()
        if choice == "0":
            return
        if not (choice.isdigit() and 1 <= int(choice) <= len(resolved)):
            continue
        label, unit, state = resolved[int(choice) - 1]
        if state in ("not installed", "n/a"):
            fail(f"{label} is not installed on this server.")
            continue
        verbs = {"1": "status", "2": "start", "3": "stop", "4": "restart", "5": "reload",
                 "6": "enable", "7": "disable"}
        print(f"\n {label}: 1 Status  2 Start  3 Stop  4 Restart  5 Reload  6 Enable at boot  7 Disable at boot")
        verb = verbs.get(input("Select: ").strip())
        if not verb:
            continue
        if verb == "status":
            _, out, err = run(["systemctl", "status", unit + ".service", "--no-pager", "-l"], timeout=10)
            print("\n" + (out or err))
            pause()
            continue
        if not need_root():
            continue
        if label == "SSH":
            if verb in ("stop", "disable") and not confirm("This can lock you out of the server.", typed="SSH"):
                fail("Cancelled.")
                continue
            if verb in ("restart", "reload"):
                ok, err = sshd_config_ok()
                if not ok:
                    fail(f"sshd config test failed, not touching the service:\n{err}")
                    continue
        if label in ("Xray", "V2Ray") and verb in ("start", "restart", "reload"):
            core = detect_core()
            if core and os.path.exists(core["config"]):
                ok_v, err_v = validate_core_config_file(core, core["config"])
                if not ok_v:
                    fail(f"{label} config validation failed:\n{err_v}")
                    continue
        if DRY_RUN:
            act(["systemctl", verb, unit + ".service"])
            dry_banner([f"Simulated '{verb}' on {unit}.service"])
            pause()
            continue
        ok, msg = act(["systemctl", verb, unit + ".service"])
        audit("service", f"{verb} {unit}")
        print(f"{GREEN}{verb} {unit}: done{RESET}" if ok else f"{RED}{verb} {unit} failed: {msg}{RESET}")
        pause()


# ───────────────────────────── backup / restore ─────────────────────────────
BACKUP_SOURCES = [
    REGISTRY, MSG_CONFIG, MSG_FILE, SSH_BANNER_FILE, SSH_BANNER_CONF, MOTD_FILE,
    "/etc/ssh/sshd_config", "/etc/ssh/sshd_config.d",
    "/usr/local/etc/xray", "/etc/xray",
    "/usr/local/etc/v2ray", "/etc/v2ray",
    "/etc/nginx", "/etc/caddy", "/etc/apache2/sites-available",
    CERT_DIR, "/etc/letsencrypt",
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def create_backup(tag=""):
    existing = [p for p in BACKUP_SOURCES if os.path.exists(p)]
    if not existing:
        print(f"{YELLOW}Nothing to back up yet.{RESET}")
        return None
    if DRY_RUN:
        print(f"{DIM}[dry-run ARCHIVE] would package: {', '.join(existing)}{RESET}")
        return None
    if not ensure_dirs():
        print(f"{RED}Cannot create {BACKUP_DIR} (need root?).{RESET}")
        return None
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    path = os.path.join(BACKUP_DIR, f"veltrix-backup{'-' + tag if tag else ''}-{stamp}.tar.gz")
    archived_items = 0
    try:
        with tarfile.open(path, "w:gz", dereference=False) as tar:
            for src in existing:
                try:
                    tar.add(src, arcname=src.lstrip("/"))
                    archived_items += 1
                except OSError as exc:
                    print(f"{YELLOW}Skipped {src}: {exc}{RESET}")
        os.chmod(path, 0o600)
        digest = sha256_file(path)
        with open(path + ".sha256", "w", encoding="utf-8") as fh:
            fh.write(f"{digest}  {os.path.basename(path)}\n")
        os.chmod(path + ".sha256", 0o600)
        meta = {
            "version": VERSION,
            "created_at": datetime.now().isoformat(timespec="seconds"),
            "hostname": socket.gethostname(),
            "sha256": digest,
            "sources": existing,
            "items": archived_items,
            "contains_tls_certs": any("letsencrypt" in s or CERT_DIR in s for s in existing),
        }
        atomic_write(path + ".meta.json", json.dumps(meta, indent=2), mode=0o600)
    except OSError as exc:
        print(f"{RED}Backup failed: {exc}{RESET}")
        return None
    audit("backup", path)
    prune_backups()
    return path


def prune_backups():
    try:
        keep = int(os.environ.get("VELTRIX_KEEP_BACKUPS", "30"))
    except ValueError:
        keep = 30
    if keep <= 0:
        return
    for pattern in ("veltrix-backup-2*.tar.gz", "veltrix-backup-pre-restore-*.tar.gz"):
        old = sorted(glob.glob(os.path.join(BACKUP_DIR, pattern)), reverse=True)[keep:]
        for path in old:
            for target in (path, path + ".sha256", path + ".meta.json"):
                try:
                    os.remove(target)
                except OSError:
                    pass


def backup_state(path):
    try:
        expected = read_text(path + ".sha256").split()[0]
    except IndexError:
        return "NO-CHECKSUM"
    try:
        return "OK" if sha256_file(path) == expected else "CORRUPT"
    except OSError:
        return "UNREADABLE"


def list_backups():
    return sorted(glob.glob(os.path.join(BACKUP_DIR, "veltrix-backup*.tar.gz")), reverse=True)


def backup_create_ui():
    header("BACKUP CONFIGURATION")
    if not need_root():
        return
    if DRY_RUN:
        create_backup()
        dry_banner(["Simulated backup creation (no archive written)"])
        pause()
        return
    path = create_backup()
    if path:
        print(f"{GREEN}Backup created:{RESET} {path} ({human_bytes(os.path.getsize(path))})")
        print(f"{DIM}Includes accounts, messages, SSH, Xray/V2Ray, web configs, and TLS certs (root-only 0600).{RESET}")
    pause()


def backup_list_ui():
    header("LIST BACKUPS")
    backups = list_backups()
    if not backups:
        print(" No backups found.")
    for i, path in enumerate(backups, 1):
        st = backup_state(path)
        col = GREEN if st == "OK" else RED
        meta_raw = read_text(path + ".meta.json")
        ver = ""
        if meta_raw:
            try:
                ver = f" [v{json.loads(meta_raw).get('version', '?')}]"
            except ValueError:
                pass
        print(f" {i:>2}. {os.path.basename(path)}  {human_bytes(os.path.getsize(path)):>9}  {col}{st}{RESET}{DIM}{ver}{RESET}")
    pause()


def safe_member(member):
    name = member.name
    # Allow regular files, directories, and symlinks inside /etc/letsencrypt/live -> ../../archive ONLY if safe relative target
    if member.issym():
        if not name.startswith("etc/letsencrypt/live/"):
            return False
        if member.linkname.startswith("/") or ".." in os.path.normpath(os.path.join(os.path.dirname(name), member.linkname)).split("/"):
            return False
    elif not (member.isfile() or member.isdir()):
        return False
    if name.startswith("/") or ".." in name.split("/"):
        return False
    prefixes = [p.lstrip("/") for p in BACKUP_SOURCES]
    return any(name == p or name.startswith(p + "/") for p in prefixes)


def restore_ui():
    header("RESTORE VERIFIED BACKUP")
    if not need_root():
        return
    backups = list_backups()
    if not backups:
        return fail("No backups found.")
    for i, path in enumerate(backups, 1):
        print(f" {i:>2}. {os.path.basename(path)}  {backup_state(path)}")
    choice = input("\nBackup number (0 = cancel): ").strip()
    if not (choice.isdigit() and 1 <= int(choice) <= len(backups)):
        return
    path = backups[int(choice) - 1]
    if backup_state(path) != "OK":
        return fail("Checksum verification failed or missing — refusing to restore this backup.")
    try:
        with tarfile.open(path, "r:gz") as tar:
            members = tar.getmembers()
            bad = [m.name for m in members if not safe_member(m)]
            if bad:
                return fail(f"Backup contains unexpected/unsafe paths, refusing: {bad[:3]}")
            files = [m.name for m in members if m.isfile()]
            print(f"\n This will overwrite {len(files)} file(s), e.g.:")
            for name in files[:8]:
                print(f"   /{name}")
            if not confirm("A safety backup of the current state is made first.", typed="RESTORE"):
                return fail("Cancelled.")
            if DRY_RUN:
                dry_banner([
                    f"Would create pre-restore safety backup",
                    f"Would extract {len(files)} verified files to /",
                    "Would validate sshd -t and Xray/V2Ray config before reporting success",
                ])
                return pause()
            safety = create_backup(tag="pre-restore")
            if safety is None:
                return fail("Could not create the safety backup — restore aborted.")
            for member in members:
                try:
                    tar.extract(member, "/", filter="fully_trusted")
                except TypeError:
                    tar.extract(member, "/")
    except (tarfile.TarError, OSError) as exc:
        return fail(f"Restore failed: {exc}")

    # Validate restored configurations BEFORE reporting success
    issues = []
    ok_ssh, err_ssh = sshd_config_ok()
    if not ok_ssh:
        issues.append(f"sshd config invalid: {err_ssh}")
    core = detect_core()
    if core and os.path.exists(core["config"]):
        ok_core, err_core = validate_core_config_file(core, core["config"])
        if not ok_core:
            issues.append(f"{core['kind']} config invalid: {err_core}")
        elif core.get("service_state") == "active":
            ok_r, err_r = act(["systemctl", "restart", core["unit"] + ".service"])
            if not ok_r:
                issues.append(f"{core['unit']} restart failed: {err_r}")

    audit("restore", path)
    if issues:
        print(f"{RED}Restore extracted files, but validation reported errors:{RESET}")
        for iss in issues:
            print(f"  - {iss}")
        print(f"{YELLOW}Pre-restore safety backup kept at: {safety}{RESET}")
    else:
        print(f"{GREEN}Restore verified and completed cleanly.{RESET}")
        print(f" Pre-restore safety backup: {safety}")
    pause()


def recovery_checks():
    header("RECOVERY CHECKS")
    backups = list_backups()
    print(f" Backups found: {len(backups)}")
    for path in backups[:5]:
        print(f"   {os.path.basename(path)}: {backup_state(path)}")
    reg = load_registry()
    missing = [n for n in ssh_accounts(reg) if not user_exists(n)]
    print(f" SSH accounts missing on the system: {', '.join(missing) or 'none'}")
    ok, err = sshd_config_ok()
    print(f" sshd configuration test: {GREEN + 'OK' if ok else RED + 'FAILED ' + err}{RESET}")
    core = detect_core()
    if core and os.path.exists(core["config"]):
        ok_c, err_c = validate_core_config_file(core, core["config"])
        print(f" {core['kind']} config test: {GREEN + 'OK' if ok_c else RED + 'FAILED ' + err_c}{RESET}")
    pause()


def backup_menu():
    while True:
        header("BACKUP & RECOVERY")
        print(" 1. Create configuration backup\n 2. List backups\n 3. Restore backup\n 4. Recovery checks\n\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        {"1": backup_create_ui, "2": backup_list_ui, "3": restore_ui, "4": recovery_checks}.get(choice, lambda: None)()


# ───────────────────────────── Firewall & Security ─────────────────────────────
def detect_active_firewall():
    """Detect genuinely ACTIVE firewall rather than first installed binary."""
    if shutil.which("ufw"):
        out = out_of(["ufw", "status"])
        if "Status: active" in out:
            return "ufw", True, out
    if shutil.which("nft"):
        rc, out, _ = run(["nft", "list", "ruleset"])
        if rc == 0 and out.strip():
            return "nftables", True, out
    if shutil.which("iptables"):
        rc, out, _ = run(["iptables", "-S"])
        if rc == 0:
            non_default = [r for r in out.splitlines() if r.startswith("-A ") and "VELTRIX_SSH" not in r]
            if non_default or "DROP" in out or "REJECT" in out:
                return "iptables", True, out
    for tool in ("ufw", "nft", "iptables"):
        if shutil.which(tool):
            return tool, False, ""
    return "none", False, ""


def _persist_iptables():
    if shutil.which("netfilter-persistent"):
        return act(["netfilter-persistent", "save"])
    if shutil.which("iptables-save") and os.path.isdir("/etc/iptables"):
        rc4, out4, err4 = run(["iptables-save"])
        if rc4 != 0 or not out4.strip():
            return False, f"iptables-save failed: {err4 or 'empty ruleset'}"
        ok4, err_w4 = atomic_write("/etc/iptables/rules.v4", out4 + "\n", mode=0o644)
        if not ok4:
            return False, f"Failed writing /etc/iptables/rules.v4: {err_w4}"
        if shutil.which("ip6tables-save"):
            rc6, out6, _ = run(["ip6tables-save"])
            if rc6 == 0 and out6.strip():
                ok6, err_w6 = atomic_write("/etc/iptables/rules.v6", out6 + "\n", mode=0o644)
                if not ok6:
                    return False, f"Saved rules.v4, but failed rules.v6: {err_w6}"
        return True, "Saved to /etc/iptables/rules.v4"
    return False, "No persistence helper (install iptables-persistent)"


def block_ip():
    header("BLOCK / UNBLOCK IP ADDRESS")
    if not need_root():
        return
    print(" 1. Block IP / CIDR\n 2. Unblock IP / CIDR\n 0. Cancel")
    mode = input("\nSelect [1/2/0]: ").strip()
    if mode == "0":
        return
    if mode not in ("1", "2"):
        return fail("Invalid choice. Enter 1 to block, 2 to unblock, or 0 to cancel.")

    raw = input("IP address or CIDR (IPv4 or IPv6, e.g. 203.0.113.7): ").strip()
    try:
        net = ipaddress.ip_network(raw, strict=False)
    except ValueError:
        return fail("That is not a valid IPv4 or IPv6 address/network.")

    client = os.environ.get("SSH_CLIENT", "").split(" ")[0]
    try:
        if mode == "1" and client and ipaddress.ip_address(client) in net:
            return fail("That range contains YOUR current SSH address — refusing to lock you out.")
    except ValueError:
        pass
    if net.is_loopback:
        return fail("Refusing to block loopback.")

    target = str(net.network_address) if net.num_addresses == 1 else str(net)
    fw_name, fw_active, _ = detect_active_firewall()

    if fw_name == "ufw" and fw_active:
        cmd = (["ufw", "insert", "1", "deny", "from", target, "to", "any"]
               if mode == "1" else ["ufw", "delete", "deny", "from", target, "to", "any"])
        backend = "ufw"
    else:
        tool = "iptables" if net.version == 4 else "ip6tables"
        if not shutil.which(tool):
            return fail(f"No supported firewall tool found ({tool} missing).")
        cmd = ([tool, "-I", "INPUT", "1", "-s", target, "-j", "DROP"]
               if mode == "1" else [tool, "-D", "INPUT", "-s", target, "-j", "DROP"])
        backend = tool

    if DRY_RUN:
        act(cmd)
        dry_banner([f"Simulated {'block' if mode == '1' else 'unblock'} of {target} via {backend}"])
        return pause()

    ok, msg = act(cmd)
    if not ok:
        return fail(f"Firewall command failed: {msg}")
    reg = load_registry()
    blocked = reg.setdefault("blocked", [])
    if mode == "1" and target not in blocked:
        blocked.append(target)
    elif mode == "2" and target in blocked:
        blocked.remove(target)
    save_registry(reg)
    audit("block-ip" if mode == "1" else "unblock-ip", f"{target} ({backend})")
    print(f"{GREEN}Done ({backend}).{RESET}")
    if backend in ("iptables", "ip6tables"):
        p_ok, p_msg = _persist_iptables()
        print(f" Persistence: {GREEN + p_msg if p_ok else YELLOW + p_msg}{RESET}")
    pause()


def firewall_overview():
    header("FIREWALL MANAGEMENT & OVERVIEW")
    fw_name, fw_active, raw_rules = detect_active_firewall()
    reg = load_registry()
    print(f" Active Firewall: {GREEN + fw_name + RESET if fw_active else YELLOW + fw_name + ' (INACTIVE)' + RESET}")
    print(f" VELTRIX Blocked: {', '.join(reg.get('blocked', [])) or 'none'}")
    line()
    if raw_rules:
        for r in raw_rules.splitlines()[:25]:
            print(" " + r)
    else:
        print(" (no active firewall rules detected)")
    line()
    print(" 1. Block / Unblock IP address")
    print(" 2. Allow a TCP/UDP port (UFW only, protects SSH)")
    print(" 3. Save iptables rules for reboot persistence")
    print("\n 0. Back")
    choice = input("\nSelect: ").strip()
    if choice == "0" or not choice:
        return
    if choice == "1":
        block_ip()
    elif choice == "2":
        if not need_root():
            return
        if not (fw_name == "ufw" and fw_active):
            return fail("UFW is not active; manage nftables/iptables manually or enable UFW carefully first.")
        p = ask_int("Port number to allow (1-65535): ", 443, 1, 65535)
        if not p:
            return pause()
        proto = input("Protocol [tcp/udp, default tcp]: ").strip().lower() or "tcp"
        if proto not in ("tcp", "udp"):
            return fail("Choose tcp or udp.")
        if DRY_RUN:
            act(["ufw", "allow", f"{p}/{proto}"])
            dry_banner([f"Simulated UFW allow {p}/{proto}"])
            return pause()
        ok, msg = act(["ufw", "allow", f"{p}/{proto}"])
        print(f"{GREEN}Allowed {p}/{proto}.{RESET}" if ok else f"{RED}Failed: {msg}{RESET}")
        pause()
    elif choice == "3":
        if not need_root():
            return
        if DRY_RUN:
            dry_banner(["Would run netfilter-persistent save / iptables-save"])
            return pause()
        ok, msg = _persist_iptables()
        print(f"{GREEN}{msg}{RESET}" if ok else f"{YELLOW}{msg}{RESET}")
        pause()


# ───────────────────────────── SSH Policy & Diagnostics ─────────────────────────────
def show_cmds(title, cmds, timeout=15):
    header(title.upper())
    for cmd in cmds:
        print(f"{BOLD}$ {' '.join(cmd)}{RESET}")
        _, out, err = run(cmd, timeout)
        print(out or f"{DIM}{err or '(no output)'}{RESET}")
        print()
    pause()


def login_history():
    show_cmds("Login history", [["last", "-n", "20"], ["lastb", "-n", "10"]])


def disk_usage_ui():
    header("INSPECT DISK USAGE")
    _, out, _ = run(["df", "-hT", "-x", "tmpfs", "-x", "devtmpfs", "-x", "overlay"])
    print(out + "\n")
    path = input("Folder to inspect [/var]: ").strip() or "/var"
    if not os.path.isdir(path):
        return fail("Not a folder.")
    _, out, _ = run(["du", "-xk", "--max-depth=1", path], timeout=60)
    rows = []
    for row in out.splitlines():
        size, _, name = row.partition("\t")
        if size.isdigit():
            rows.append((int(size), name))
    for size, name in sorted(rows, reverse=True)[:12]:
        print(f" {human_bytes(size * 1024):>10}  {name}")
    pause()


def search_accounts():
    header("SEARCH ACCOUNT RECORDS")
    q = input("Search text: ").strip().lower()
    reg = load_registry()
    hits = {n: r for n, r in reg["accounts"].items()
            if q in n.lower() or q in r.get("note", "").lower() or q in status_of(r).lower()
            or q in r.get("expiry", "") or q in r.get("proto", "").lower()}
    line()
    for name in sorted(hits):
        r = hits[name]
        print(f" {name:<16} {r.get('proto'):<11} {status_of(r):<10} {r.get('expiry')}  {r.get('note', '')}")
    if not hits:
        print(" No matching records.")
    pause()


def ssh_hardening():
    header("SSH AUTHENTICATION POLICY & HARDENING")
    sshd = shutil.which("sshd") or "/usr/sbin/sshd"
    cfg = dict(row.split(" ", 1) for row in out_of([sshd, "-T"]).splitlines() if " " in row)
    if not cfg:
        return fail("Could not read the effective sshd configuration (needs root).")
    reg = load_registry()
    has_ssh_accts = len(ssh_accounts(reg)) > 0

    print(f" Port: {cfg.get('port', '?')} | Managed password-based SSH accounts: {len(ssh_accounts(reg))}\n")
    pw_val = cfg.get("passwordauthentication", "?")
    if has_ssh_accts:
        pw_ok = pw_val == "yes"
        pw_status = GREEN + "[ OK ]" if pw_ok else YELLOW + "[WARN]"
        pw_note = "Password auth enabled (REQUIRED for VELTRIX customer SSH accounts; protect root with key-only below)"
    else:
        pw_ok = pw_val == "no"
        pw_status = GREEN + "[ OK ]" if pw_ok else YELLOW + "[INFO]"
        pw_note = "No managed customer SSH accounts; key-only PasswordAuthentication=no recommended for admins"

    print(f" {pw_status}{RESET} passwordauthentication = {pw_val}   {DIM}{pw_note}{RESET}")

    checks = [
        ("permitrootlogin", lambda v: v in ("no", "prohibit-password", "without-password"),
         "Administrator/root login must NOT accept passwords (use SSH keys)"),
        ("permitemptypasswords", lambda v: v == "no", "Empty passwords must be refused"),
        ("maxauthtries", lambda v: int(v) <= 4, "Limit login attempts to 4 or fewer"),
        ("x11forwarding", lambda v: v == "no", "X11 forwarding should be off"),
        ("allowtcpforwarding", lambda v: v in ("yes", "all", "local") if has_ssh_accts else True,
         "TCP forwarding needed for SSH client tunnels (ssh -D)"),
    ]
    for key, good, text in checks:
        val = cfg.get(key, "?")
        try:
            ok = good(val)
        except ValueError:
            ok = False
        print(f" {GREEN + '[ OK ]' if ok else YELLOW + '[WARN]'}{RESET} {key} = {val}   {DIM}{text}{RESET}")
    line()
    print(f" {DIM}Note: Never disable global PasswordAuthentication while customer SSH accounts rely on passwords.{RESET}")
    pause()


def dns_menu():
    while True:
        header("DNS MANAGEMENT & DIAGNOSTICS")
        dns_unit, dns_st = first_unit(("systemd-resolved", "dnsmasq", "named", "unbound"))
        print(f" DNS Service: {dns_unit} ({state_color(dns_st)}{dns_st}{RESET})")
        ns = [r.split()[1] for r in read_text("/etc/resolv.conf").splitlines() if r.startswith("nameserver")]
        print(f" Active Resolvers (/etc/resolv.conf): {', '.join(ns) or 'unknown'}")
        line()
        print(" 1. Test domain resolution (A / AAAA / TXT)")
        print(" 2. Inspect /etc/hosts and /etc/resolv.conf")
        print(" 3. Check DNS service status")
        print("\n 0. Back")
        choice = input("\nSelect: ").strip()
        if choice == "0":
            return
        if choice == "1":
            dom = input("Domain to resolve (e.g. example.com): ").strip()
            if not re.fullmatch(r"[A-Za-z0-9.-]+", dom):
                fail("Invalid domain.")
                continue
            cmds = [["getent", "ahosts", dom]]
            if shutil.which("dig"):
                cmds.append(["dig", "+short", dom, "A"])
                cmds.append(["dig", "+short", dom, "AAAA"])
            show_cmds(f"DNS Lookup: {dom}", cmds)
        elif choice == "2":
            show_cmds("Hosts & Resolv.conf", [["cat", "/etc/resolv.conf"], ["cat", "/etc/hosts"]])
        elif choice == "3":
            _, out, err = run(["systemctl", "status", dns_unit + ".service", "--no-pager", "-l"])
            print("\n" + (out or err))
            pause()


def admin_accounts():
    header("ADMINISTRATOR ACCOUNTS")
    for group in ("sudo", "wheel", "admin"):
        try:
            print(f" group {group}: {', '.join(grp.getgrnam(group).gr_mem) or '(no members)'}")
        except KeyError:
            pass
    print(" UID 0 accounts: " + ", ".join(p.pw_name for p in pwd.getpwall() if p.pw_uid == 0))
    pause()


def privilege_review():
    header("PRIVILEGE REVIEW")
    extra = [p.pw_name for p in pwd.getpwall() if p.pw_uid == 0 and p.pw_name != "root"]
    print(f" Extra UID 0 accounts: {', '.join(extra) or 'none'}")
    nopass = []
    for path in ["/etc/sudoers"] + glob.glob("/etc/sudoers.d/*"):
        nopass += [f"{path}: {r.strip()}" for r in read_text(path).splitlines() if "NOPASSWD" in r and not r.strip().startswith("#")]
    print(f" NOPASSWD sudo rules: {len(nopass)}")
    for entry in nopass:
        print(f"   {entry}")
    empty = [r.split(":")[0] for r in read_text("/etc/shadow").splitlines() if r.split(":")[1:2] == [""]]
    print(f" Accounts with an empty password: {', '.join(empty) or ('none' if read_text('/etc/shadow') else 'unknown (needs root)')}")
    pause()


def server_hw():
    header("HARDWARE AND VIRTUALIZATION")
    print(f" Virtualization: {out_of(['systemd-detect-virt']) or 'none / unknown'}")
    for row in out_of(["lscpu"]).splitlines():
        if row.split(":")[0].strip() in ("Architecture", "CPU(s)", "Model name"):
            print(" " + row)
    print("\n" + out_of(["free", "-h"]) + "\n\n" + out_of(["lsblk", "-o", "NAME,SIZE,TYPE,MOUNTPOINT"]))
    pause()


def server_os():
    header("OPERATING SYSTEM AND KERNEL")
    for row in read_text("/etc/os-release").splitlines():
        if row.startswith("PRETTY_NAME="):
            print(f" OS:     {row.split('=', 1)[1].strip(chr(34))}")
    print(f" Kernel: {platform.release()}\n Arch:   {platform.machine()}\n {out_of(['uname', '-a'])}")
    pause()


def server_ip():
    header("IP, HOSTNAME AND DOMAIN DETAILS")
    print(f" Hostname: {socket.gethostname()}\n FQDN:     {socket.getfqdn()}\n Public:   {public_ip() or 'unknown'}\n")
    print(out_of(["ip", "-br", "addr"]))
    ns = [r.split()[1] for r in read_text("/etc/resolv.conf").splitlines() if r.startswith("nameserver")]
    print(f"\n DNS servers: {', '.join(ns) or 'unknown'}")
    pause()


def version_info():
    header("VERSION AND BUILD INFORMATION")
    print(f" DEIZZEN VELTRIX {VERSION}\n Python {platform.python_version()}")
    for label, cmd in (("OpenSSH", ["ssh", "-V"]), ("Xray", ["xray", "version"]), ("V2Ray", ["v2ray", "version"]),
                       ("vnStat", ["vnstat", "--version"]), ("Nginx", ["nginx", "-v"]), ("Certbot", ["certbot", "--version"])):
        _, out, err = run(cmd)
        print(f" {label}: {(out or err).splitlines()[0] if (out or err) else 'not installed'}")
    pause()


def ports_diag():
    show_cmds("Service and port diagnostics", [["ss", "-tulnp"]])


def log_inspection():
    unit = input("Service to inspect [ssh]: ").strip() or "ssh"
    if not re.fullmatch(r"[A-Za-z0-9@._-]+", unit):
        return fail("Invalid service name.")
    if shutil.which("journalctl"):
        show_cmds(f"Logs: {unit}", [["journalctl", "-u", unit, "-n", "40", "--no-pager"]])
    else:
        show_cmds("Auth log", [["tail", "-n", "40", "/var/log/auth.log"]])


def account_report():
    header("UNIFIED ACCOUNT, TRAFFIC & EXPIRY REPORT")
    reg = load_registry()
    if is_root() and not DRY_RUN:
        sync_all_traffic(reg)
        save_registry(reg)
    for proto in ALL_PROTOS:
        accts = accounts_by_proto(reg, proto)
        if accts:
            print(f"\n{BOLD}{proto.upper()}{RESET}")
            print_accounts(reg, proto=proto, detailed=True)
    if not reg["accounts"]:
        print(" (no managed accounts)")
    pause()


# ───────────────────────────── menus ─────────────────────────────
DIRECTORY = [
    ("Create SSH account", ssh_create),
    ("Reset SSH password", ssh_reset),
    ("Create VLESS account", lambda: proxy_create("vless")),
    ("Create Trojan account", lambda: proxy_create("trojan")),
    ("Rotate Trojan credential", lambda: proxy_reset("trojan")),
    ("Create VMess account", lambda: proxy_create("vmess")),
    ("Create Shadowsocks account", lambda: proxy_create("shadowsocks")),
    ("Configure Core & Protocol Inbounds", core_menu),
    ("Server Welcome Message", server_message_menu),
    ("Show traffic & quotas", traffic_menu),
    ("Renew SSH account", ssh_renew),
    ("Suspend SSH account", ssh_suspend),
    ("Check service health", service_health),
    ("Back up configuration", backup_create_ui),
    ("Restore verified backup", restore_ui),
    ("Firewall & Block IP", firewall_overview),
    ("View login history", login_history),
    ("Restart service", service_control),
    ("Inspect disk usage", disk_usage_ui),
    ("Search account records", search_accounts),
]


def action_directory():
    header("UNIVERSAL ACTION DIRECTORY")
    print("Search across supported actions. Type a keyword (e.g. vless, trojan, message, backup, ip).")
    query = input("\nSearch: ").strip().lower()
    matches = [item for item in DIRECTORY if query in item[0].lower()] if query else DIRECTORY
    line()
    if not matches:
        print(YELLOW + "No matching actions." + RESET)
        return pause()
    for i, (name, _) in enumerate(matches, 1):
        print(f" {i:>2}. {name}")
    choice = input("\nNumber to run (Enter = back): ").strip()
    if choice.isdigit() and 1 <= int(choice) <= len(matches):
        matches[int(choice) - 1][1]()


def more_actions_menu():
    sections = [
        ("1", "Security Center", [
            ("Firewall overview & rules", firewall_overview),
            ("Block / Unblock IP address", block_ip),
            ("SSH authentication policy & hardening", ssh_hardening),
            ("Login and access review", login_history),
            ("Privilege review", privilege_review),
        ]),
        ("2", "Administrator & Permissions", [
            ("Administrator accounts", admin_accounts),
            ("Privilege review", privilege_review),
        ]),
        ("3", "Server Information", [
            ("Hardware and virtualization", server_hw),
            ("Operating system and kernel", server_os),
            ("IP, hostname and domain details", server_ip),
            ("Version and build information", version_info),
        ]),
        ("4", "Universal Action Directory", [
            ("Search all available actions", action_directory),
        ]),
        ("5", "Diagnostics & Troubleshooting", [
            ("Service and port diagnostics (ss -tulnp)", ports_diag),
            ("DNS diagnostics", dns_menu),
            ("Log inspection", log_inspection),
            ("Health check (--check)", lambda: (header("HEALTH CHECK"), health_check(), pause())),
        ]),
        ("6", "Reports & Server Welcome Message", [
            ("Server Welcome Message (MOTD / Banner)", server_message_menu),
            ("Unified account & expiry report", account_report),
            ("Traffic & quota reports", traffic_menu),
        ]),
        ("7", "Core Installation & Maintenance", [
            ("Install / Update Xray Core", install_xray_core),
            ("Task Manager & Cron Automation", task_manager_menu),
            ("SSL / TLS Certificates", ssl_menu),
        ]),
        ("8", "Service Information & Control", [
            ("Service health overview", service_health),
            ("Service control (start/stop/restart)", service_control),
        ]),
        ("9", "Backup & Recovery", [
            ("Create configuration backup", backup_create_ui),
            ("List backups", backup_list_ui),
            ("Restore verified backup", restore_ui),
            ("Recovery checks", recovery_checks),
        ]),
        ("10", "Protocol Management", [
            ("SSH Account Management", account_menu),
            ("VLESS Management", lambda: proxy_menu("vless")),
            ("Trojan Management", lambda: proxy_menu("trojan")),
            ("VMess Management", lambda: proxy_menu("vmess")),
            ("Shadowsocks Management", lambda: proxy_menu("shadowsocks")),
            ("Core & Transport Inbounds", core_menu),
        ]),
        ("0", "Back to dashboard", []),
    ]
    while True:
        header("MORE ACTIONS — ADVANCED MANAGEMENT")
        for key, title, _ in sections:
            print(f" [{CYAN}{key:>2}{RESET}] {title}")
        line()
        choice = input("VELTRIX / MORE > ").strip()
        selected = next((s for s in sections if s[0] == choice), None)
        if not selected:
            print(YELLOW + "Choose one of the listed options." + RESET)
            pause()
            continue
        if choice == "0":
            return
        _, title, items = selected
        header(title.upper())
        for i, (name, _) in enumerate(items, 1):
            print(f" {i:>2}. {name}")
        pick = input("\nNumber to open (Enter = back): ").strip()
        if pick.isdigit() and 1 <= int(pick) <= len(items):
            items[int(pick) - 1][1]()


LETTER_MODULES = [
    ("A", "Dashboard & Monitoring"), ("B", "Core Server & Transport Management"),
    ("C", "SSH & Client Account Management"), ("D", "Protocol Management Hub"),
    ("E", "Traffic & Quota Management"), ("F", "Expiry & Subscription Management"),
    ("G", "Server Information & Settings"), ("H", "DNS Management & Diagnostics"),
    ("I", "Backup & Recovery"), ("J", "Task Manager & Core Installation"),
    ("K", "Unified Account Reports"), ("L", "Diagnostics & Troubleshooting"),
    ("M", "Universal Action Directory"), ("N", "Administrator & Permissions"),
    ("S", "Security Center"), ("W", "Server Welcome Message"), ("X", "Exit"),
]
LETTER_ACTIONS = {
    "B": core_menu,
    "C": account_menu,
    "D": core_menu,
    "E": traffic_menu,
    "F": expiry_menu,
    "G": server_os,
    "H": dns_menu,
    "I": backup_menu,
    "J": task_manager_menu,
    "K": account_report,
    "L": ports_diag,
    "M": action_directory,
    "N": admin_accounts,
    "S": firewall_overview,
    "W": server_message_menu,
}


def main_menu():
    while True:
        header("MAIN CONTROL MENU")
        for key, name in LETTER_MODULES:
            print(f" {CYAN}{key}{RESET}  {name}")
        line()
        print(" Tip: use the letter shown beside a module.")
        choice = input("\nVELTRIX > ").strip().upper()
        if choice in ("A", "DASHBOARD"):
            return None
        if choice == "X":
            return "exit"
        if choice in LETTER_ACTIONS:
            LETTER_ACTIONS[choice]()
        else:
            print(YELLOW + "Choose one of the displayed module letters." + RESET)
            pause()


DASH_ACTIONS = {
    "1": account_menu,
    "2": lambda: proxy_menu("vless"),
    "3": lambda: proxy_menu("trojan"),
    "4": dns_menu,
    "5": core_menu,
    "6": service_control,
    "7": ssl_menu,
    "8": traffic_menu,
    "9": expiry_menu,
    "10": task_manager_menu,
    "11": backup_create_ui,
    "12": restore_ui,
    "W": server_message_menu,
}


def health_check():
    colors = {"OK": GREEN, "WARN": YELLOW, "FAIL": RED}
    problems = 0

    def row(level, text):
        print(f" {colors[level]}[{level:^4}]{RESET} {text}")

    print(f"DEIZZEN VELTRIX {VERSION} - health check\n")
    row("OK", f"Python {platform.python_version()}")
    row("OK" if is_root() else "WARN", "running as root" if is_root() else "not root (read-only views only)")
    for tool in ("useradd", "usermod", "userdel", "chage", "chpasswd", "pkill", "ps", "ip", "ss", "systemctl"):
        if shutil.which(tool):
            row("OK", tool)
        else:
            row("FAIL", f"{tool} missing (required)")
            problems += 1
    optional = (
        ("vnstat", "overall server traffic"),
        ("iptables", "firewall & SSH per-user accounting"),
        ("ufw", "firewall"),
        ("xray", "Xray proxy core (VLESS/Trojan/VMess/SS)"),
        ("v2ray", "V2Ray proxy core (alternative)"),
        ("openssl", "self-signed TLS certificates"),
        ("certbot", "Let's Encrypt TLS certificates"),
        ("qrencode", "terminal QR code generation"),
    )
    for tool, why in optional:
        row("OK" if shutil.which(tool) else "WARN", f"{tool} ({why})" + ("" if shutil.which(tool) else " - not installed"))

    core = detect_core()
    if core:
        row("OK", f"Proxy core: {core['kind']} ({core['service_state']}) | config: {core['config']}")
        if os.path.exists(core["config"]):
            ok_c, msg_c = validate_core_config_file(core, core["config"])
            row("OK" if ok_c else "FAIL", f"Core config validation: {msg_c}")
            if not ok_c:
                problems += 1
    else:
        row("WARN", "Neither xray nor v2ray is installed (proxy protocols unavailable until installed)")

    fw_name, fw_active, _ = detect_active_firewall()
    row("OK" if fw_active else "WARN", f"Firewall: {fw_name} ({'active' if fw_active else 'inactive'})")

    for label, path in (("data folder", HOME_DIR), ("backup folder", BACKUP_DIR)):
        target = path if os.path.isdir(path) else (os.path.dirname(path.rstrip("/")) or "/")
        row("OK" if os.access(target, os.W_OK) else "WARN", f"{label}: {path}")

    reg = load_registry()
    accts = reg["accounts"]
    missing_ssh = [n for n in ssh_accounts(reg) if not user_exists(n)]
    row("WARN" if missing_ssh else "OK", f"{len(accts)} total managed account(s)"
        + (f"; missing Linux users: {', '.join(missing_ssh)}" if missing_ssh else ""))
    stale = [n for n, r in accts.items() if r.get("status") != "SUSPENDED" and status_of(r) in ("EXPIRED", "QUOTA-HIT")]
    row("WARN" if stale else "OK", "expired/over-quota not yet locked: " + (", ".join(stale) + " (run --sweep)" if stale else "none"))
    print("\n" + ("Problems found." if problems else "All required checks passed."))
    return 1 if problems else 0


def main():
    global DRY_RUN
    ap = argparse.ArgumentParser(description="DEIZZEN VELTRIX VPS control center")
    ap.add_argument("--dry-run", action="store_true", help="simulate operations without changing files/services")
    ap.add_argument("--sweep", action="store_true", help="sync traffic, lock expired/over-quota accounts, exit (cron)")
    ap.add_argument("--traffic-sync", action="store_true", help="sync per-account traffic & enforce quotas, exit (cron)")
    ap.add_argument("--backup", action="store_true", help="create a verified configuration backup and exit (cron)")
    ap.add_argument("--check", action="store_true", help="health check of tools, core, folders and registry")
    ap.add_argument("--version", action="version", version=f"DEIZZEN VELTRIX {VERSION}")
    args = ap.parse_args()
    DRY_RUN = args.dry_run

    if args.check:
        sys.exit(health_check())
    if args.backup:
        if not (is_root() or DRY_RUN):
            sys.exit("--backup needs root.")
        if DRY_RUN:
            create_backup()
            print("DRY-RUN: backup simulation completed (no file written).")
            sys.exit(0)
        path = create_backup()
        print(f"Backup created: {path}" if path else "No backup created.")
        sys.exit(0 if path else 1)
    if args.traffic_sync:
        if not (is_root() or DRY_RUN):
            sys.exit("--traffic-sync needs root.")
        if DRY_RUN:
            print("DRY-RUN: traffic sync & quota enforcement simulated.")
            return
        reg, _, msg = sync_all_traffic()
        locked = sweep_expired_and_quotas(reg)
        print(f"{msg} | Suspended: {', '.join(locked) if locked else 'none'}")
        return
    if args.sweep:
        if not (is_root() or DRY_RUN):
            sys.exit("--sweep needs root.")
        if DRY_RUN:
            print("DRY-RUN: sweep simulated (no accounts suspended).")
            return
        locked = sweep_expired()
        print(f"Locked {len(locked)} expired/over-quota account(s): {', '.join(locked)}" if locked else "No expired or over-quota accounts.")
        return

    public_ip(wait=0)
    try:
        while True:
            dashboard()
            choice = input("\nVELTRIX > ").strip().upper()
            if choice in ("", "R", "A", "DASHBOARD"):
                continue
            if choice == "X":
                break
            if choice == "M":
                more_actions_menu()
            elif choice == "O":
                if main_menu() == "exit":
                    break
            elif choice in DASH_ACTIONS:
                DASH_ACTIONS[choice]()
            else:
                print(YELLOW + "Choose a number, W, M, O, R or X." + RESET)
                pause()
    except (KeyboardInterrupt, EOFError):
        pass
    print("\nDEIZZEN VELTRIX closed.")


if __name__ == "__main__":
    main()

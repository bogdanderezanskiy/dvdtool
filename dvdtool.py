#!/usr/bin/env python3
"""dvdtool: find optical drives, open/close the tray, check that a disc reads, save it as an ISO image.

Console:
  dvdtool                     drive and disc status
  dvdtool list                all optical drives and what they can do
  dvdtool watch               print every tray / disc change (Ctrl+C to stop)
  dvdtool open | close        open / close the tray
  dvdtool wait [--timeout S]  wait until a disc is inserted and ready
  dvdtool read [--iso FILE]   read the whole disc (speed, bad sectors, SHA-256), optionally into an ISO
  dvdtool mount | unmount     mount the disc through udisks (like the file manager does)
  dvdtool gui                 a small window with the same actions

Python standard library only (tkinter for the window). Uses udisksctl, blkid and udev's cdrom_id when present.
"""

from __future__ import annotations

import argparse
import collections
import errno
import fcntl
import hashlib
import os
import queue
import re
import shutil
import stat
import struct
import subprocess
import sys
import threading
import time
from dataclasses import dataclass

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
    from tkinter.scrolledtext import ScrolledText
except ImportError:  # the console part works without python3-tk
    tk = None

# --- linux/cdrom.h, linux/fs.h -------------------------------------------------------------------
CDROMEJECT = 0x5309
CDROMCLOSETRAY = 0x5319
CDROM_DRIVE_STATUS = 0x5326
CDROM_DISC_STATUS = 0x5327
CDROM_LOCKDOOR = 0x5329
CDSL_CURRENT = 0x7FFFFFFF
BLKGETSIZE64 = 0x80081272

CDS_NO_INFO, CDS_NO_DISC, CDS_TRAY_OPEN, CDS_DRIVE_NOT_READY, CDS_DISC_OK = range(5)
CDS_AUDIO, CDS_DATA_1, CDS_DATA_2, CDS_XA_2_1, CDS_XA_2_2, CDS_MIXED = range(100, 106)

DRIVE_TEXT = {
    CDS_NO_INFO: "привод не сообщает состояние",
    CDS_NO_DISC: "лоток закрыт, диска нет",
    CDS_TRAY_OPEN: "лоток открыт",
    CDS_DRIVE_NOT_READY: "диск раскручивается…",
    CDS_DISC_OK: "диск готов",
}
CONTENT_TEXT = {
    CDS_AUDIO: "аудио",
    CDS_DATA_1: "данные",
    CDS_DATA_2: "данные",
    CDS_XA_2_1: "данные",
    CDS_XA_2_2: "данные",
    CDS_MIXED: "данные + аудио",
}
MEDIA_NAMES = {
    "CD": "CD-ROM", "CD_R": "CD-R", "CD_RW": "CD-RW",
    "DVD": "DVD-ROM", "DVD_R": "DVD-R", "DVD_RW": "DVD-RW", "DVD_RW_RO": "DVD-RW", "DVD_RW_SEQ": "DVD-RW",
    "DVD_R_DL": "DVD-R DL", "DVD_R_DL_SEQ": "DVD-R DL", "DVD_R_DL_JR": "DVD-R DL",
    "DVD_PLUS_R": "DVD+R", "DVD_PLUS_RW": "DVD+RW", "DVD_PLUS_R_DL": "DVD+R DL", "DVD_PLUS_RW_DL": "DVD+RW DL",
    "DVD_RAM": "DVD-RAM",
    "BD": "BD-ROM", "BD_R": "BD-R", "BD_R_SRM": "BD-R", "BD_R_RRM": "BD-R", "BD_RE": "BD-RE",
}
SECTOR = 2048
ONE_X = {"CD": 153_600, "DVD": 1_385_000, "BD": 4_495_500}  # bytes per second at "1x"
CDROM_ID = next((p for p in ("/usr/lib/udev/cdrom_id", "/lib/udev/cdrom_id") if os.access(p, os.X_OK)), None)


class DvdError(Exception):
    """An error whose text is meant for the user."""


def errtext(e: BaseException) -> str:
    if isinstance(e, OSError) and not isinstance(e, DvdError) and e.strerror:
        return e.strerror
    return str(e) or e.__class__.__name__


# --- small helpers -------------------------------------------------------------------------------
def fmt_size(n: int | None) -> str:
    if n is None:
        return "—"
    for unit, div in (("ГБ", 1e9), ("МБ", 1e6), ("КБ", 1e3)):
        if n >= div:
            return f"{n / div:.2f} {unit}"
    return f"{n} Б"


def fmt_time(sec: float | None) -> str:
    if sec is None:
        return "—"
    h, rem = divmod(int(sec), 3600)
    m, s = divmod(rem, 60)
    return f"{h}:{m:02}:{s:02}" if h else f"{m:02}:{s:02}"


def fmt_ranges(lbas: list[int], limit: int = 6) -> str:
    ranges: list[list[int]] = []
    for lba in sorted(lbas):
        if ranges and lba == ranges[-1][1] + 1:
            ranges[-1][1] = lba
        else:
            ranges.append([lba, lba])
    parts = [str(a) if a == b else f"{a}–{b}" for a, b in ranges[:limit]]
    if len(ranges) > limit:
        rest = len(ranges) - limit
        word = "участок" if rest % 10 == 1 and rest % 100 != 11 else \
            "участка" if rest % 10 in (2, 3, 4) and rest % 100 not in (12, 13, 14) else "участков"
        parts.append(f"и ещё {rest} {word}")
    return "секторы " + ", ".join(parts)


def _read(path: str) -> str:
    try:
        with open(path) as f:
            return f.read().strip()
    except OSError:
        return ""


def _run(cmd: list[str], timeout: float = 30) -> tuple[int, str, str]:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr.strip()
    except FileNotFoundError:
        return 127, "", f"{cmd[0]} не установлен"
    except subprocess.TimeoutExpired:
        return 124, "", f"{cmd[0]}: нет ответа за {timeout:.0f} с"


def _kv(text: str) -> dict[str, str]:
    return dict(line.split("=", 1) for line in text.splitlines() if "=" in line)


def _open_nb(dev: str) -> int:
    """Open without waiting for media. O_NONBLOCK also keeps the kernel from auto-closing an open tray."""
    try:
        return os.open(dev, os.O_RDONLY | os.O_NONBLOCK)
    except PermissionError:
        raise DvdError(f"нет доступа к {dev}: нужна группа cdrom или локальный вход в систему") from None
    except FileNotFoundError:
        raise DvdError(f"{dev} не найден: привод отключён?") from None


# --- drives --------------------------------------------------------------------------------------
@dataclass
class Drive:
    dev: str
    vendor: str
    model: str
    bus: str
    reads: list[str]
    writer: bool
    can_close: bool

    @property
    def title(self) -> str:
        bus = {"usb": "USB", "ata": "SATA", "scsi": "SCSI"}.get(self.bus, self.bus)
        return " ".join(f"{self.dev} — {self.vendor} {self.model} ({bus})".split())

    @property
    def abilities(self) -> str:
        return f"читает {'/'.join(self.reads)}, {'пишущий' if self.writer else 'только чтение'}"


def _cdrom_caps() -> dict[str, dict[str, str]]:
    """/proc/sys/dev/cdrom/info as {"sr0": {"Can close tray": "1", ...}}."""
    rows = {}
    for line in _read("/proc/sys/dev/cdrom/info").splitlines():
        key, sep, vals = line.partition(":")
        if sep:
            rows[key.strip()] = vals.split()
    names = rows.get("drive name", [])
    return {n: {k: v[i] for k, v in rows.items() if i < len(v)} for i, n in enumerate(names)}


def find_drives() -> list[Drive]:
    caps = _cdrom_caps()
    names = sorted((n for n in os.listdir("/sys/block") if re.fullmatch(r"sr\d+", n)), key=lambda n: int(n[2:]))
    drives = []
    for name in names:
        dev, sysdev = f"/dev/{name}", f"/sys/block/{name}/device"
        props = _kv(_run(["udevadm", "info", "--query=property", f"--name={dev}"], timeout=5)[1])
        path = os.path.realpath(sysdev)
        drive_keys = [k for k, v in props.items()
                      if v == "1" and k.startswith("ID_CDROM_") and not k.startswith("ID_CDROM_MEDIA")]
        drives.append(Drive(
            dev=dev,
            vendor=_read(f"{sysdev}/vendor") or props.get("ID_VENDOR", ""),
            model=_read(f"{sysdev}/model") or props.get("ID_MODEL", ""),
            bus=props.get("ID_BUS") or ("usb" if "/usb" in path else "ata" if "/ata" in path else "?"),
            reads=[f for f in ("CD", "DVD", "BD") if f"ID_CDROM_{f}" in drive_keys] or ["CD"],
            writer=any(k.endswith(("_R", "_RW", "_RAM", "_RE")) for k in drive_keys),
            can_close=caps.get(name, {}).get("Can close tray", "1") == "1",
        ))
    return drives


def pick_device(dev: str | None) -> str:
    if dev:
        if not os.path.exists(dev):
            raise DvdError(f"{dev} не найден")
        return dev
    drives = find_drives()
    if not drives:
        raise DvdError("оптические приводы не найдены: привод подключён и определился? (см. lsblk, dmesg)")
    return drives[0].dev


# --- status --------------------------------------------------------------------------------------
@dataclass
class Status:
    drive: int
    mountpoint: str = ""
    content: int | None = None      # CDS_AUDIO / CDS_DATA_1 / ...
    media: str = ""                 # "DVD-R"
    family: str = ""                # CD / DVD / BD, for the "8x" speed display
    state: str = ""                 # blank / appendable / complete
    data_tracks: int | None = None
    audio_tracks: int | None = None
    size: int | None = None         # what the drive reports
    fs_size: int | None = None      # ISO 9660 volume size, if there is one
    fs_type: str = ""
    label: str = ""

    @property
    def ready(self) -> bool:
        return self.drive == CDS_DISC_OK

    @property
    def blank(self) -> bool:
        return self.state == "blank"

    @property
    def audio_only(self) -> bool:
        return self.content == CDS_AUDIO or (self.data_tracks == 0 and bool(self.audio_tracks))

    @property
    def readable(self) -> bool:
        return self.ready and not self.blank and not self.audio_only

    @property
    def read_size(self) -> int:
        """The ISO 9660 volume when it fits on the device: the run-out blocks past it on CD-R/DVD-R often
        don't read and would show up as bogus errors. Otherwise the whole device."""
        if self.fs_size and self.size and self.fs_size <= self.size:
            return self.fs_size
        return self.size or 0

    def rows(self) -> list[tuple[str, str]]:
        rows = [("Состояние", DRIVE_TEXT.get(self.drive, f"код {self.drive}"))]
        if self.ready:
            kind = self.media or "диск"
            if self.blank:
                kind += ", чистый (читать нечего)"
            elif self.audio_only:
                kind += ", аудио-CD"
            elif self.content in CONTENT_TEXT:
                kind += f", {CONTENT_TEXT[self.content]}"
            rows.append(("Диск", kind))
            if self.readable:
                fs = self.fs_type or "не распознана"
                rows.append(("Файловая система", f"{fs}, метка «{self.label}»" if self.label else fs))
                size = fmt_size(self.size)
                if self.read_size != self.size:
                    size += f" (данные: {fmt_size(self.read_size)})"
                rows.append(("Размер", size))
        rows.append(("Смонтирован", self.mountpoint or "нет"))
        return rows


def drive_status(dev: str) -> int:
    fd = _open_nb(dev)
    try:
        return fcntl.ioctl(fd, CDROM_DRIVE_STATUS, CDSL_CURRENT)
    finally:
        os.close(fd)


def _content(dev: str) -> int | None:
    fd = _open_nb(dev)
    try:
        return fcntl.ioctl(fd, CDROM_DISC_STATUS, 0)
    except OSError:
        return None
    finally:
        os.close(fd)


def device_size(path: str) -> int:
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    try:
        if stat.S_ISBLK(os.fstat(fd).st_mode):
            return struct.unpack("Q", fcntl.ioctl(fd, BLKGETSIZE64, bytes(8)))[0]
        return os.fstat(fd).st_size
    finally:
        os.close(fd)


def iso9660_size(dev: str, session_offset: int = 0) -> int | None:
    """Volume size from the ISO 9660 primary volume descriptor of the last session, or None."""
    try:
        fd = _open_nb(dev)
        try:
            pvd = os.pread(fd, SECTOR, session_offset + 16 * SECTOR)
        finally:
            os.close(fd)
    except (OSError, DvdError):
        return None
    if len(pvd) < 132 or pvd[:6] != b"\x01CD001":
        return None
    return struct.unpack_from("<I", pvd, 80)[0] * (struct.unpack_from("<H", pvd, 128)[0] or SECTOR)


def mountpoint(dev: str) -> str:
    real = os.path.realpath(dev)
    try:
        with open("/proc/self/mounts") as f:
            for line in f:
                src, target = line.split()[:2]
                if src in (dev, real):
                    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), target)
    except OSError:
        pass
    return ""


def _media(props: dict[str, str]) -> tuple[str, str]:
    """From cdrom_id output: ID_CDROM_MEDIA_DVD_PLUS_R=1 -> ("DVD+R", "DVD")."""
    for key, val in props.items():
        if val != "1" or not key.startswith("ID_CDROM_MEDIA_"):
            continue
        code = key[len("ID_CDROM_MEDIA_"):]
        if code.startswith(("STATE", "SESSION", "TRACK")):
            continue
        family = "BD" if code.startswith("BD") else "DVD" if "DVD" in code else "CD"
        return MEDIA_NAMES.get(code, code.replace("_PLUS_", "+").replace("_", "-")), family
    return "", ""


def get_status(dev: str, deep: bool = True) -> Status:
    """deep=False only asks the drive for tray/disc state (cheap, safe to poll)."""
    st = Status(drive=drive_status(dev), mountpoint=mountpoint(dev))
    if not (deep and st.ready):
        return st
    st.content = _content(dev)
    props = _kv(_run([CDROM_ID, dev], timeout=30)[1]) if CDROM_ID else {}
    st.media, st.family = _media(props)
    st.state = props.get("ID_CDROM_MEDIA_STATE", "")
    for attr, key in (("data_tracks", "ID_CDROM_MEDIA_TRACK_COUNT_DATA"),
                      ("audio_tracks", "ID_CDROM_MEDIA_TRACK_COUNT_AUDIO")):
        if props.get(key, "").isdigit():
            setattr(st, attr, int(props[key]))
    if st.blank or st.audio_only:
        return st
    st.size = device_size(dev)
    last_session = props.get("ID_CDROM_MEDIA_SESSION_LAST_OFFSET", "0")
    st.fs_size = iso9660_size(dev, int(last_session) if last_session.isdigit() else 0)
    blk = _kv(_run(["blkid", "-p", "-o", "export", dev], timeout=30)[1])
    st.fs_type, st.label = blk.get("TYPE", ""), blk.get("LABEL", "")
    return st


# --- actions -------------------------------------------------------------------------------------
def mount(dev: str) -> str:
    if mp := mountpoint(dev):
        return mp
    code, out, err = _run(["udisksctl", "mount", "--no-user-interaction", "-b", dev], timeout=60)
    if code != 0:
        raise DvdError(f"не удалось смонтировать: {err or out}".strip())
    return mountpoint(dev) or out.strip()


def unmount(dev: str) -> None:
    if not mountpoint(dev):
        return
    code, out, err = _run(["udisksctl", "unmount", "--no-user-interaction", "-b", dev], timeout=60)
    if code != 0:
        raise DvdError(f"не удалось размонтировать (открыты файлы с диска?): {err or out}".strip())


def open_tray(dev: str) -> None:
    unmount(dev)
    fd = _open_nb(dev)
    try:
        try:
            fcntl.ioctl(fd, CDROM_LOCKDOOR, 0)
        except OSError:
            pass
        try:
            fcntl.ioctl(fd, CDROMEJECT, 0)
            return
        except OSError as e:
            failure = e
    finally:
        os.close(fd)
    # EBUSY means another program holds the device open; eject(1) falls back to a raw SCSI command.
    if shutil.which("eject") and _run(["eject", dev], timeout=30)[0] == 0:
        return
    raise DvdError(f"лоток не открылся: {errtext(failure)}")


def close_tray(dev: str, wait: float = 5.0) -> bool:
    """True if the drive reports the tray closed afterwards. Slim drives have no motor to pull it in."""
    fd = _open_nb(dev)
    try:
        fcntl.ioctl(fd, CDROMCLOSETRAY, 0)
    except OSError:
        pass  # checked below
    finally:
        os.close(fd)
    deadline = time.monotonic() + wait
    while time.monotonic() < deadline:
        if drive_status(dev) != CDS_TRAY_OPEN:
            return True
        time.sleep(0.5)
    return False


def wait_ready(dev: str, timeout: float | None = None, stop: threading.Event | None = None,
               on_change=None, poll: float = 1.0) -> bool:
    deadline = None if timeout is None else time.monotonic() + timeout
    last = None
    while True:
        s = drive_status(dev)
        if s != last:
            if on_change:
                on_change(s)
            last = s
        if s == CDS_DISC_OK:
            return True
        if (stop is not None and stop.is_set()) or (deadline is not None and time.monotonic() >= deadline):
            return False
        time.sleep(poll)


# --- reading -------------------------------------------------------------------------------------
@dataclass
class Progress:
    done: int
    total: int
    bad: int
    speed: float          # bytes/s over the last few seconds
    eta: float | None
    note: str = ""


@dataclass
class ReadResult:
    done: int
    total: int
    bad_lbas: list[int]
    elapsed: float
    sha256: str | None    # only when the whole range was read
    stopped: bool

    @property
    def complete(self) -> bool:
        return not self.stopped and self.done >= self.total

    @property
    def avg_speed(self) -> float:
        return self.done / self.elapsed if self.elapsed > 0 else 0.0


def read_disc(dev: str, out_path: str | None = None, total: int | None = None, on_progress=None,
              stop: threading.Event | None = None, chunk: int = 32 * SECTOR) -> ReadResult:
    """Read the disc start to end. A chunk that fails is re-read sector by sector; unreadable sectors
    become zeros in the image and are listed in bad_lbas. An incomplete image file is deleted."""
    total = total or device_size(dev)
    fd = _open_nb(dev)
    out = open(out_path, "wb") if out_path else None
    digest = hashlib.sha256()
    bad: list[int] = []
    done, stopped, finished = 0, False, False
    t0 = last_report = time.monotonic()
    window = collections.deque([(t0, 0)])

    def report(pos: int, note: str = "", force: bool = False) -> None:
        nonlocal last_report
        now = time.monotonic()
        if on_progress is None or (not force and now - last_report < 0.25):
            return
        last_report = now
        while len(window) > 1 and now - window[0][0] > 5:
            window.popleft()
        t, d = window[0]
        speed = (pos - d) / (now - t) if now > t else 0.0
        avg = pos / (now - t0) if now > t0 else 0.0
        on_progress(Progress(pos, total, len(bad), speed, (total - pos) / avg if avg > 0 else None, note))

    def salvage(start: int, n: int) -> bytes:
        parts = []
        for off in range(start, start + n, SECTOR):
            if stop is not None and stop.is_set():
                break
            size = min(SECTOR, start + n - off)
            try:
                data = os.pread(fd, size, off)
            except OSError as e:
                if e.errno == errno.ENOMEDIUM:
                    raise DvdError("диск извлечён во время чтения") from None
                bad.append(off // SECTOR)
                data = b""
            parts.append(data.ljust(size, b"\0"))
            report(off + size, "ошибка чтения, читаю по одному сектору")
        return b"".join(parts)

    try:
        while done < total:
            if stop is not None and stop.is_set():
                stopped = True
                break
            n = min(chunk, total - done)
            try:
                data = os.pread(fd, n, done)
            except OSError as e:
                if e.errno == errno.ENOMEDIUM:
                    raise DvdError("диск извлечён во время чтения") from None
                data = salvage(done, n)
            if not data:
                break  # the device ended earlier than its reported size
            digest.update(data)
            if out:
                out.write(data)
            if done // (64 << 20) != (done + len(data)) // (64 << 20):
                os.posix_fadvise(fd, 0, done, os.POSIX_FADV_DONTNEED)  # don't fill RAM with the disc
            done += len(data)
            window.append((time.monotonic(), done))
            report(done)
        stopped = stopped or (stop is not None and stop.is_set() and done < total)
        report(done, force=True)
        finished = True
    finally:
        os.close(fd)
        if out:
            out.close()
            if not finished or stopped or done < total:
                os.remove(out_path)
    return ReadResult(done, total, bad, time.monotonic() - t0,
                      digest.hexdigest() if done >= total and not stopped else None, stopped)


def result_lines(res: ReadResult, family: str = "", out_path: str | None = None) -> list[str]:
    one_x = ONE_X.get(family)
    speed = f"{res.avg_speed / 1e6:.1f} МБ/с" + (f" ({res.avg_speed / one_x:.1f}x)" if one_x else "")
    if res.stopped:
        lines = [f"Остановлено: прочитано {fmt_size(res.done)} из {fmt_size(res.total)}."]
    elif res.done < res.total:
        lines = [f"Диск закончился раньше, чем сообщил привод: {fmt_size(res.done)} из {fmt_size(res.total)}."]
    else:
        lines = [f"Прочитано {fmt_size(res.done)} за {fmt_time(res.elapsed)}, в среднем {speed}."]
    if res.bad_lbas:
        lines.append(f"Нечитаемых секторов: {len(res.bad_lbas)} ({fmt_ranges(res.bad_lbas)}).")
        if family == "DVD":
            lines.append("Если это лицензионный DVD-Video, ошибки могут быть из-за защиты CSS, а не из-за диска.")
        if out_path and res.complete:
            lines.append("В образе эти секторы заполнены нулями.")
    elif res.complete:
        lines.append("Ошибок чтения нет.")
    if res.sha256:
        lines.append(f"SHA-256: {res.sha256}")
    if out_path:
        lines.append(f"Образ сохранён: {out_path}" if res.complete else "Неполный образ удалён.")
    return lines


# --- console -------------------------------------------------------------------------------------
def _print_rows(st: Status, indent: str = "  ", skip_first: bool = False) -> None:
    for key, val in st.rows()[1 if skip_first else 0:]:
        print(f"{indent}{key + ':':<18}{val}")


def _stamp(msg: str) -> None:
    print(f"{time.strftime('%H:%M:%S')}  {msg}", flush=True)


def cmd_status(args) -> int:
    dev = pick_device(args.device)
    drive = next((d for d in find_drives() if d.dev == dev), None)
    print(drive.title if drive else dev)
    _print_rows(get_status(dev))
    return 0


def cmd_list(args) -> int:
    drives = find_drives()
    if not drives:
        raise DvdError("оптические приводы не найдены")
    for d in drives:
        print(d.title)
        print(f"  {d.abilities}; сейчас: {DRIVE_TEXT.get(drive_status(d.dev), '?')}")
    return 0


def cmd_watch(args) -> int:
    dev = pick_device(args.device)
    print(f"Слежу за {dev}. Ctrl+C — выход.")
    last = None
    while True:
        s = drive_status(dev)
        if s != last:
            _stamp(DRIVE_TEXT.get(s, f"код {s}"))
            if s == CDS_DISC_OK:
                _print_rows(get_status(dev), indent=" " * 10, skip_first=True)
            last = s
        time.sleep(1)


def cmd_open(args) -> int:
    open_tray(pick_device(args.device))
    print("Лоток открыт.")
    return 0


def cmd_close(args) -> int:
    if close_tray(pick_device(args.device)):
        print("Лоток закрыт.")
        return 0
    raise DvdError("лоток не закрылся сам: у тонких (slim) приводов его задвигают рукой до щелчка")


def cmd_wait(args) -> int:
    dev = pick_device(args.device)
    ok = wait_ready(dev, args.timeout, on_change=lambda s: _stamp(DRIVE_TEXT.get(s, f"код {s}")))
    if not ok:
        raise DvdError("диск так и не стал готов")
    _print_rows(get_status(dev), skip_first=True)
    return 0


def cmd_read(args) -> int:
    dev = pick_device(args.device)
    if args.wait:
        wait_ready(dev, on_change=lambda s: _stamp(DRIVE_TEXT.get(s, f"код {s}")))
    st = get_status(dev)
    if not st.ready:
        raise DvdError(f"{DRIVE_TEXT.get(st.drive, 'диск не готов')}: читать нечего (или запустите с --wait)")
    if st.blank:
        raise DvdError("диск чистый, читать нечего")
    if st.audio_only:
        raise DvdError("это аудио-CD: его дорожки не читаются как образ. Для музыки нужен cdparanoia "
                       "(sudo apt install cdparanoia)")
    total = st.read_size
    out = None
    if args.iso:
        out = os.path.abspath(args.iso)
        if os.path.exists(out) and not args.force:
            raise DvdError(f"{out} уже существует (--force, чтобы перезаписать)")
        free = shutil.disk_usage(os.path.dirname(out)).free
        if free < total:
            raise DvdError(f"мало места: нужно {fmt_size(total)}, свободно {fmt_size(free)}")
    label = f" «{st.label}»" if st.label else ""
    print(f"Читаю {st.media or 'диск'}{label}: {fmt_size(total)}" + (f" → {out}" if out else ""))

    one_x, tty = ONE_X.get(st.family), sys.stdout.isatty()
    last_line = 0.0

    def show(p: Progress) -> None:
        nonlocal last_line
        x = f" ({p.speed / one_x:4.1f}x)" if one_x else ""
        line = (f"{p.done * 100 / p.total:5.1f}%  {fmt_size(p.done)} / {fmt_size(p.total)}  "
                f"{p.speed / 1e6:5.1f} МБ/с{x}  осталось {fmt_time(p.eta)}  ошибок: {p.bad}")
        if p.note:
            line += f"  [{p.note}]"
        if tty:
            sys.stdout.write("\r\033[K" + line)
            sys.stdout.flush()
        elif time.monotonic() - last_line >= 10:
            print(line, flush=True)
            last_line = time.monotonic()

    try:
        res = read_disc(dev, out, total, show)
    finally:
        if tty:
            print()
    for line in result_lines(res, st.family, out):
        print(line)
    return 0 if res.complete and not res.bad_lbas else 2


def cmd_mount(args) -> int:
    print(mount(pick_device(args.device)))
    return 0


def cmd_unmount(args) -> int:
    unmount(pick_device(args.device))
    print("Размонтирован.")
    return 0


# --- window --------------------------------------------------------------------------------------
STATUS_KEYS = ("Состояние", "Диск", "Файловая система", "Размер", "Смонтирован")


class App:
    def __init__(self, root, device: str | None = None):
        self.root = root
        self.q: queue.Queue = queue.Queue()
        self.drives: list[Drive] = []
        self.drive: Drive | None = None
        self.status: Status | None = None
        self.want_dev = device
        self.busy = ""              # the running operation, "" when idle
        self.polling = False
        self.need_deep = True       # re-probe the disc on the next poll
        self.ticks = 0
        self.closing = False
        self.stop = threading.Event()

        root.title("DVD-утилита")
        root.minsize(680, 520)
        style = ttk.Style(root)
        if "clam" in style.theme_names():
            style.theme_use("clam")
        pad = {"padx": 10, "pady": 4}

        top = ttk.Frame(root)
        top.pack(fill="x", **pad)
        ttk.Label(top, text="Привод:").pack(side="left")
        self.combo = ttk.Combobox(top, state="readonly")
        self.combo.pack(side="left", padx=6, fill="x", expand=True)
        self.combo.bind("<<ComboboxSelected>>", lambda _e: self.select(self.combo.current()))
        ttk.Button(top, text="Найти приводы", command=self.refresh_drives).pack(side="left")

        box = ttk.LabelFrame(root, text="Состояние")
        box.pack(fill="x", **pad)
        self.values = {}
        for i, key in enumerate(STATUS_KEYS):
            ttk.Label(box, text=key + ":").grid(row=i, column=0, sticky="w", padx=8, pady=2)
            self.values[key] = ttk.Label(box, text="—")
            self.values[key].grid(row=i, column=1, sticky="w", padx=8, pady=2)
        self.btn_folder = ttk.Button(box, text="Открыть папку", command=self.open_folder)
        self.btn_folder.grid(row=len(STATUS_KEYS) - 1, column=2, sticky="e", padx=8, pady=2)
        box.columnconfigure(1, weight=1)

        self.buttons = {}
        for row in ((("open", "Открыть лоток", self.do_open), ("close", "Закрыть лоток", self.do_close),
                     ("mount", "Смонтировать", self.do_mount), ("unmount", "Размонтировать", self.do_unmount)),
                    (("verify", "Проверить чтение", lambda: self.do_read(None)),
                     ("iso", "Сохранить ISO…", self.ask_iso), ("stop", "Стоп", self.do_stop))):
            frame = ttk.Frame(root)
            frame.pack(fill="x", **pad)
            for key, text, cmd in row:
                self.buttons[key] = ttk.Button(frame, text=text, command=cmd)
                self.buttons[key].pack(side="left", padx=(0, 6))

        prog = ttk.Frame(root)
        prog.pack(fill="x", **pad)
        self.bar = ttk.Progressbar(prog, maximum=1000)
        self.bar.pack(fill="x")
        self.prog_text = ttk.Label(prog, text="")
        self.prog_text.pack(anchor="w", pady=(4, 0))

        logbox = ttk.LabelFrame(root, text="Журнал")
        logbox.pack(fill="both", expand=True, **pad)
        self.log_view = ScrolledText(logbox, height=10, state="disabled", wrap="word")
        self.log_view.pack(fill="both", expand=True, padx=4, pady=4)

        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.update_buttons()
        self.refresh_drives()
        root.after(100, self.pump)
        root.after(500, self.poll)

    # plumbing
    def log(self, msg: str) -> None:
        self.log_view.configure(state="normal")
        self.log_view.insert("end", f"{time.strftime('%H:%M:%S')}  {msg}\n")
        self.log_view.see("end")
        self.log_view.configure(state="disabled")

    def bg(self, fn, done=None, busy: str = "") -> None:
        """Run fn() in a thread; done(result, error) then runs in the UI thread."""
        if busy:
            self.busy = busy
            self.update_buttons()

        def work():
            try:
                res, err = fn(), None
            except Exception as e:  # reported in the log, the window keeps working
                res, err = None, e
            self.q.put(lambda: self._finish(busy, done, res, err))

        threading.Thread(target=work, daemon=True).start()

    def _finish(self, busy, done, res, err) -> None:
        if busy:
            self.busy = ""
        if done:
            done(res, err)
        elif err:
            self.log(f"Ошибка: {errtext(err)}")
        if self.closing and not self.busy:
            self.root.destroy()
            return
        self.update_buttons()

    def pump(self) -> None:
        try:
            while True:
                self.q.get_nowait()()
        except queue.Empty:
            pass
        if not self.closing or self.busy:
            self.root.after(100, self.pump)

    # drives and status
    def refresh_drives(self, quiet: bool = False) -> None:
        def done(drives, err):
            if err:
                self.log(f"Не удалось найти приводы: {errtext(err)}")
                return
            had = bool(self.drives)
            self.drives = drives
            self.combo["values"] = [d.title for d in drives]
            if not drives:
                self.drive, self.status = None, None
                self.combo.set("")
                if not quiet or had:
                    self.log("Оптические приводы не найдены. Подключите привод — окно найдёт его само.")
                self.render_status()
                self.update_buttons()
                return
            devs = [d.dev for d in drives]
            want = self.drive.dev if self.drive else self.want_dev
            self.select(devs.index(want) if want in devs else 0)

        self.bg(find_drives, done)

    def select(self, idx: int) -> None:
        if idx < 0 or idx >= len(self.drives):
            return
        d = self.drives[idx]
        self.combo.current(idx)
        if self.drive is None or self.drive.dev != d.dev:
            self.drive, self.status, self.need_deep = d, None, True
            self.log(f"Привод: {d.title}; {d.abilities}.")
            self.render_status()
        self.update_buttons()

    def poll(self) -> None:
        self.root.after(1500, self.poll)
        self.ticks += 1
        if self.closing or self.polling or self.busy:
            return
        if self.drive is None:
            if self.ticks % 3 == 0:
                self.refresh_drives(quiet=True)
            return
        dev, deep = self.drive.dev, self.need_deep
        last = self.status.drive if self.status else None
        self.polling = True

        def fn():
            s = drive_status(dev)
            if deep or s != last:
                return get_status(dev, deep=True), True
            return Status(drive=s, mountpoint=mountpoint(dev)), False

        def done(res, err):
            self.polling = False
            if self.drive is None or self.drive.dev != dev:
                return
            if err:
                if not os.path.exists(dev):
                    self.log(f"Привод {dev} отключён.")
                    self.drive, self.status, self.drives = None, None, []
                    self.combo["values"] = []
                    self.combo.set("")
                    self.render_status()
                elif self.status is not None:
                    self.log(f"Привод не отвечает: {errtext(err)}")
                    self.status = None
                    self.render_status()
                return
            st, full = res
            self.need_deep = False
            if full:
                self.set_status(st)
            elif self.status and st.mountpoint != self.status.mountpoint:
                self.status.mountpoint = st.mountpoint
                self.render_status()

        self.bg(fn, done)

    def set_status(self, st: Status) -> None:
        old, self.status = self.status, st
        if old is None or old.drive != st.drive:
            self.log(DRIVE_TEXT.get(st.drive, f"Состояние: код {st.drive}").capitalize())
            for key, val in st.rows()[1:-1]:
                self.log(f"    {key}: {val}")
            if st.ready and st.audio_only:
                self.log("    Аудио-CD не читается как образ; для музыки нужен cdparanoia.")
        self.render_status()
        self.update_buttons()

    def render_status(self) -> None:
        rows = dict(self.status.rows()) if self.status else {}
        for key in STATUS_KEYS:
            self.values[key].configure(text=rows.get(key, "—"))

    def update_buttons(self) -> None:
        st, idle = self.status, not self.busy and not self.closing
        ready = bool(st and st.readable)
        mounted = bool(st and st.mountpoint)
        tray_open = bool(st and st.drive == CDS_TRAY_OPEN)
        enabled = {
            "open": idle and self.drive is not None and not tray_open,
            "close": idle and tray_open,
            "mount": idle and ready and not mounted,
            "unmount": idle and mounted,
            "verify": idle and ready,
            "iso": idle and ready,
            "stop": self.busy == "read" and not self.stop.is_set(),
        }
        for key, button in self.buttons.items():
            button.state(["!disabled"] if enabled[key] else ["disabled"])
        self.btn_folder.state(["!disabled"] if mounted else ["disabled"])
        self.combo.state(["!disabled"] if idle else ["disabled"])

    # actions
    def do_open(self) -> None:
        self.log("Открываю лоток…")

        def done(_res, err):
            self.need_deep = True
            if err:
                self.log(f"Лоток не открылся: {errtext(err)}")

        dev = self.drive.dev
        self.bg(lambda: open_tray(dev), done, busy="open")

    def do_close(self) -> None:
        self.log("Закрываю лоток…")

        def done(closed, err):
            self.need_deep = True
            if err:
                self.log(f"Лоток не закрылся: {errtext(err)}")
            elif not closed:
                self.log("Лоток не закрылся сам: у тонких (slim) приводов его задвигают рукой до щелчка.")

        dev = self.drive.dev
        self.bg(lambda: close_tray(dev), done, busy="close")

    def do_mount(self) -> None:
        def done(mp, err):
            if err:
                self.log(errtext(err).capitalize())
                return
            self.log(f"Смонтирован: {mp}")
            if self.status:
                self.status.mountpoint = mp
                self.render_status()

        dev = self.drive.dev
        self.bg(lambda: mount(dev), done, busy="mount")

    def do_unmount(self) -> None:
        def done(_res, err):
            if err:
                self.log(errtext(err).capitalize())
                return
            self.log("Размонтирован.")
            if self.status:
                self.status.mountpoint = ""
                self.render_status()

        dev = self.drive.dev
        self.bg(lambda: unmount(dev), done, busy="unmount")

    def open_folder(self) -> None:
        if self.status and self.status.mountpoint:
            subprocess.Popen(["xdg-open", self.status.mountpoint],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def ask_iso(self) -> None:
        st = self.status
        name = re.sub(r"[^\w.-]+", "_", st.label).strip("_") or "disc"
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Сохранить образ диска", initialdir=os.path.expanduser("~"),
            initialfile=f"{name}.iso", defaultextension=".iso",
            filetypes=[("Образ ISO", "*.iso"), ("Все файлы", "*")])
        if not path:
            return
        free = shutil.disk_usage(os.path.dirname(path)).free
        if free < st.read_size:
            messagebox.showerror("DVD-утилита", f"Мало места: нужно {fmt_size(st.read_size)}, "
                                               f"свободно {fmt_size(free)}.", parent=self.root)
            return
        self.do_read(path)

    def do_read(self, out_path: str | None) -> None:
        st, dev = self.status, self.drive.dev
        total, family, one_x = st.read_size, st.family, ONE_X.get(st.family)
        self.stop.clear()
        self.bar["value"] = 0
        self.log(f"{'Сохраняю образ: ' + out_path if out_path else 'Проверяю чтение'} ({fmt_size(total)})…")

        def progress(p: Progress) -> None:
            self.q.put(lambda: self.show_progress(p, one_x))

        def done(res, err):
            self.need_deep = True
            if err:
                self.log(f"Чтение прервано: {errtext(err)}")
                if out_path:
                    self.log("Неполный образ удалён.")
                return
            for line in result_lines(res, family, out_path):
                self.log(line)

        self.bg(lambda: read_disc(dev, out_path, total, progress, self.stop), done, busy="read")

    def show_progress(self, p: Progress, one_x: int | None) -> None:
        self.bar["value"] = p.done * 1000 / p.total if p.total else 0
        x = f" ({p.speed / one_x:.1f}x)" if one_x else ""
        text = (f"{fmt_size(p.done)} из {fmt_size(p.total)} · {p.speed / 1e6:.1f} МБ/с{x} · "
                f"осталось {fmt_time(p.eta)} · ошибок: {p.bad}")
        self.prog_text.configure(text=text + (f" · {p.note}" if p.note else ""))

    def do_stop(self) -> None:
        self.stop.set()
        self.log("Останавливаю чтение…")
        self.update_buttons()

    def on_close(self) -> None:
        if self.busy == "read":
            if not messagebox.askyesno("DVD-утилита", "Идёт чтение диска. Остановить и закрыть окно?",
                                       parent=self.root):
                return
            self.stop.set()
            self.closing = True  # _finish() closes the window once the reader has cleaned up
            self.log("Останавливаю чтение, окно закроется само…")
            self.update_buttons()
            return
        self.root.destroy()


def cmd_gui(args) -> int:
    if tk is None:
        raise DvdError("нет tkinter: sudo apt install python3-tk")
    if not (os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY")):
        raise DvdError("нет графического сеанса; используйте консольные команды (dvdtool --help)")
    root = tk.Tk()
    App(root, args.device)
    root.mainloop()
    return 0


# --- entry point ---------------------------------------------------------------------------------
COMMANDS = {
    "status": (cmd_status, "состояние привода и диска (по умолчанию)"),
    "list": (cmd_list, "все оптические приводы"),
    "watch": (cmd_watch, "показывать изменения лотка и диска"),
    "open": (cmd_open, "открыть лоток"),
    "close": (cmd_close, "закрыть лоток"),
    "wait": (cmd_wait, "ждать, пока диск будет готов"),
    "read": (cmd_read, "прочитать весь диск: скорость, ошибки, SHA-256; --iso сохраняет образ"),
    "mount": (cmd_mount, "смонтировать диск"),
    "unmount": (cmd_unmount, "размонтировать диск"),
    "gui": (cmd_gui, "окно"),
}


def main(argv: list[str] | None = None) -> int:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("-d", "--device", default=argparse.SUPPRESS,
                        help="устройство, например /dev/sr0 (по умолчанию первый найденный привод)")
    ap = argparse.ArgumentParser(prog="dvdtool", parents=[common],
                                 description="Оптический привод: найти, открыть/закрыть лоток, "
                                             "проверить чтение диска, снять ISO.")
    sub = ap.add_subparsers(dest="cmd", metavar="команда")
    parsers = {name: sub.add_parser(name, parents=[common], help=text) for name, (_, text) in COMMANDS.items()}
    parsers["wait"].add_argument("--timeout", type=float, help="сколько секунд ждать (по умолчанию без ограничения)")
    parsers["read"].add_argument("--iso", metavar="ФАЙЛ", help="сохранить образ диска в файл")
    parsers["read"].add_argument("--force", action="store_true", help="перезаписать существующий файл")
    parsers["read"].add_argument("--wait", action="store_true", help="сначала дождаться, пока диск будет готов")
    args = ap.parse_args(argv)
    args.device = getattr(args, "device", None)
    try:
        return COMMANDS[args.cmd or "status"][0](args)
    except DvdError as e:
        print(f"dvdtool: {e}", file=sys.stderr)
        return 1
    except OSError as e:
        print(f"dvdtool: {errtext(e)}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print()
        return 130


if __name__ == "__main__":
    sys.exit(main())

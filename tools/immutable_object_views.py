"""Strict same-filesystem views for immutable, authenticated Lean objects.

Never copy on link failure. The caller must not write through any installed
alias: publish freshly built objects under previously unused names. Removing a
view (unlink/rmtree) is safe. Hash checks compare bytes on name collisions.
"""
import hashlib
import json
import os
from pathlib import Path
import stat


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def hardlink_object(source, target, *, allow_identical=False):
    source, target = Path(source).resolve(strict=True), Path(target)
    if not stat.S_ISREG(source.stat().st_mode):
        raise ValueError(f"not a regular source object: {source}")
    target.parent.mkdir(parents=True, exist_ok=True)
    if source.stat().st_dev != target.parent.stat().st_dev:
        raise OSError(f"cross-device object view prohibited: {source} -> {target}")
    try:
        os.link(source, target)
    except FileExistsError:
        if not allow_identical or target.is_symlink() or not target.is_file():
            raise ValueError(f"refusing existing object destination: {target}")
        if not source.samefile(target) and digest(source) != digest(target):
            raise ValueError(f"object hash collision: {target}")
    # Never chmod through a link: it changes every alias's inode.


def merge_objects(source, target):
    source, target = Path(source), Path(target)
    if not source.is_dir() or not target.is_dir():
        raise ValueError("object merge requires existing source and target trees")
    if source.stat().st_dev != target.stat().st_dev:
        raise OSError(f"cross-device object merge prohibited: {source} -> {target}")
    count = 0
    for obj in sorted(source.rglob("*.olean")):
        hardlink_object(obj, target / obj.relative_to(source), allow_identical=True)
        count += 1
    return count


def require_space(path, phase, reserve_bytes=512 * 1024**2, reserve_inodes=1024):
    """Minimum headroom gate; not a bound on Lean's next object size."""
    path = Path(path)
    fs = os.statvfs(path)
    available = fs.f_bavail * fs.f_frsize
    print(json.dumps({"phase": phase, "path": str(path),
                      "device": path.stat().st_dev, "available_bytes": available,
                      "available_inodes": fs.f_favail,
                      "reserve_bytes": reserve_bytes,
                      "reserve_inodes": reserve_inodes}), flush=True)
    if available < reserve_bytes or fs.f_favail < reserve_inodes:
        raise OSError(f"insufficient disk headroom before {phase}: {available} bytes, {fs.f_favail} inodes")


def allocated_inventory(*roots):
    """Sum allocated file bytes once per (device, inode), across views."""
    seen, devices = set(), {}
    for root in map(Path, roots):
        for p in root.rglob("*"):
            if p.is_symlink() or not p.is_file():
                continue
            st = p.stat()
            key = st.st_dev, st.st_ino
            if key in seen:
                continue
            seen.add(key)
            d = devices.setdefault(str(st.st_dev), {"files": 0, "allocated_bytes": 0})
            d["files"] += 1
            d["allocated_bytes"] += st.st_blocks * 512
    print(json.dumps({"unique_allocated_inventory": devices,
                      "roots": [str(p) for p in roots]}), flush=True)
    return devices

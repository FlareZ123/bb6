#!/usr/bin/env python3
"""Restore and authenticate the locally kernel-checked arithmetic source."""
import base64
import hashlib
import lzma
from pathlib import Path

root = Path(__file__).resolve().parent
raw = lzma.decompress(base64.b64decode((root / "HighRotationArithmetic.lean.xz.b64").read_bytes()))
assert hashlib.sha256(raw).hexdigest() == "455d602e9dfa42b2b832ae545a426ac058ab6f518c7192e4ad1a878c6813ce60"
(root / "HighRotationArithmetic.lean").write_bytes(raw)

raw = lzma.decompress(base64.b64decode((root / "HighRotationBridge.lean.xz.b64").read_bytes()))
assert hashlib.sha256(raw).hexdigest() == "570a496231fdc5905a0b69d9837eb3abc00989f496a651992885e1aedded98df"
(root / "HighRotationBridge.lean").write_bytes(raw)

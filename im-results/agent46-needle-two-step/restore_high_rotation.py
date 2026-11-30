#!/usr/bin/env python3
"""Restore and authenticate the locally kernel-checked arithmetic sources."""
import base64
import hashlib
import lzma
from pathlib import Path

root = Path(__file__).resolve().parent
hashes = {
    "HighRotationArithmetic.lean": "455d602e9dfa42b2b832ae545a426ac058ab6f518c7192e4ad1a878c6813ce60",
    "HighRotationBridge.lean": "570a496231fdc5905a0b69d9837eb3abc00989f496a651992885e1aedded98df",
    "HighRotationHalf.lean": "ba7ca7a18929f018584c85147242cbaa13ae5b5cc01d0eca2be61a8fc784ef2c",
    "HighRotationRoster.lean": "bd0cd23932f5fb4f170a66118eb1f9bdbe01a0381458a77d3ac42cf7a241973e",
    "ShallowRotation.lean": "280deadaf6cfae9d8c92271677d1a3af6970a2f7402a88af800b0d662f7972f7",
    "AffineExactInverse.lean": "a4a7e082de25eb89f12e95b75f08797db789bbee0811be6a350274b653737088",
}
for name, expected in hashes.items():
    raw = lzma.decompress(base64.b64decode((root / (name + ".xz.b64")).read_bytes()))
    assert hashlib.sha256(raw).hexdigest() == expected, name
    (root / name).write_bytes(raw)

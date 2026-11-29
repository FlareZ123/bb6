#!/usr/bin/env python3
"""Materialize the exact source archive for the Raw39 1LB proof modules."""
import base64
import hashlib
import json
import lzma
from pathlib import Path

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT / "lb-witnesses.json").read_text())
raw = lzma.decompress(base64.b64decode((ROOT / "Raw39LBProofs.json.xz.b64").read_text()))
actual = hashlib.sha256(raw).hexdigest()
expected = data["proof_source_sha256"]
if actual != expected:
    raise SystemExit(f"Raw39LB proof-source digest mismatch: {actual} != {expected}")
sources = json.loads(raw)
if not isinstance(sources, dict) or not sources:
    raise SystemExit("Raw39LB source archive is not a nonempty filename/source mapping")
for name, source in sources.items():
    if not name.endswith(".lean") or Path(name).name != name:
        raise SystemExit(f"unsafe Raw39LB source filename: {name!r}")
    if not isinstance(source, str):
        raise SystemExit(f"Raw39LB source is not text: {name}")
    (ROOT / name).write_text(source)
print(f"Materialized {len(sources)} hash-verified Raw39LB Lean source modules")

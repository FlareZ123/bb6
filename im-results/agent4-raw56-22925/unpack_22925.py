"""Reconstruct the exact locally kernel-checked Lean sources."""
import base64
import gzip
import hashlib
from pathlib import Path
import sys

src = Path(__file__).resolve().parent
dest = Path(sys.argv[1]) if len(sys.argv) > 1 else src
dest.mkdir(parents=True, exist_ok=True)
for name, expected in {
    "Raw56LE22925Grammar.lean": "e3fbdc78884e561aa9a19b7df7960a5e3a9ec4ba368351a27d0685bdf5219262",
    "Raw56LE22925.lean": "9ddab92c961b264ba6661ba45d06e14b27f8cfdb9bc15d2999e4953ad80198be",
}.items():
    data = gzip.decompress(base64.b64decode((src / (name + ".gz.b64")).read_bytes()))
    assert hashlib.sha256(data).hexdigest() == expected, name
    (dest / name).write_bytes(data)
    print(name, expected)

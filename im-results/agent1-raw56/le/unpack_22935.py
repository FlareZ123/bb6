"""Materialize the exact checked ternary-counter proof."""
from pathlib import Path
import base64
import gzip
import hashlib
import sys

here = Path(__file__).resolve().parent
source = gzip.decompress(base64.b64decode((here / "Raw56LE22935.lean.gz.b64").read_bytes()))
assert hashlib.sha256(source).hexdigest() == "469d77a26f2105115e725556237097e5d801398af0548490ec56e9e350b13c25"
Path(sys.argv[1]).write_bytes(source)

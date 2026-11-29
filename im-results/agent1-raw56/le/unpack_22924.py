"""Materialize the exact checked affine cycle proof."""
from pathlib import Path
import base64
import gzip
import hashlib
import sys

here = Path(__file__).resolve().parent
source = gzip.decompress(base64.b64decode((here / "Raw56LE22924.lean.gz.b64").read_bytes()))
assert hashlib.sha256(source).hexdigest() == "46da8468a182fdeae0a57d41b69afba3fd2b68e3c147446a625c5c9b761191c6"
Path(sys.argv[1]).write_bytes(source)

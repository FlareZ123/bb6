import base64
import gzip
import hashlib
from pathlib import Path

here = Path(__file__).resolve().parent
src = gzip.decompress(base64.b64decode((here / "Raw56LE22928.lean.gz.b64").read_text()))
assert hashlib.sha256(src).hexdigest() == "a595cf1fee2a03087238a08a506e6afca62efb5bf33159c75a1de32a8f8bab70"
(here / "Raw56LE22928.lean").write_bytes(src)

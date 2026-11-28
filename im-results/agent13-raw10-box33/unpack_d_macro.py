from pathlib import Path
import base64
import hashlib
import lzma

HERE = Path(__file__).resolve().parent
NAME = "Box33D17V12DMacro.lean"
EXPECTED = "a63e414d362c5333ff75c977eb23405022bd4e446d56bf54dd0b00ce9b03e3b4"

if __name__ == "__main__":
    source = lzma.decompress(base64.b64decode((HERE / (NAME + ".xz.b64")).read_text().strip()))
    actual = hashlib.sha256(source).hexdigest()
    if actual != EXPECTED:
        raise ValueError(f"SHA256 mismatch: {actual} != {EXPECTED}")
    (HERE / NAME).write_bytes(source)
    print(NAME, actual)

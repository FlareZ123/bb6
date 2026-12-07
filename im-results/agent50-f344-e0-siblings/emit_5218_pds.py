#!/usr/bin/env python3
"""Replay frozen 1RE row 5218 via the existing independent radix emitter."""
import base64, hashlib, json, sys, zlib
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent11-raw56-radix"))
from emit_radix import emit

def build(out):
    raw = zlib.decompress(base64.b64decode((HERE / "OneRE5218PDS.zlib.b64").read_text()))
    assert hashlib.sha256(raw).hexdigest() == "2145e22e67785aa1e1fbb7a70aa9515a26d71d45cc67365552e15c6851f00ae2"
    d = json.loads(raw)
    assert d["table"] == "1RB0RC0LA---1LD1RD1LE1RA1RE0LF1RC0LF"
    assert d["counts"] == [275,263,5445,621]
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    assert emit(d["table"],d["left"],d["right"],out/"OneRE5218PDS.lean","BB6.Agent50OneRE5218PDS") == (5445,621)

if __name__ == "__main__":
    build(sys.argv[1])

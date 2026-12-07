#!/usr/bin/env python3
"""Replay the frozen 8228 two-DFA witness and emit a kernel-checkable theorem."""
import hashlib
import json
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent11-raw56-radix"))
from emit_radix import emit

def build(out):
    raw = (HERE / "OneLF8228PDS.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "78ead6c4fc8673493d80d8a9a85d2f34cc37e51feda9631e7434c278f8c895e2"
    d = json.loads(raw)
    assert d["table"] == "1RB0RC0LA0RA1LD1RB1LE---1LF0LD1RA1LB"
    assert d["counts"] == [129, 244, 8698, 464]
    assert [len(d[x]) for x in ("left", "right")] == [258, 488]
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    assert emit(d["table"], d["left"], d["right"], out / "OneLF8228PDS.lean",
                "BB6.Agent50OneLF8228PDS") == (8698, 464)
    print("8228 exact static witness replay passed", flush=True)

if __name__ == "__main__":
    build(sys.argv[1])

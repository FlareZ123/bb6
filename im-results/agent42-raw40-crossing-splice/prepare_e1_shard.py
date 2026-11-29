#!/usr/bin/env python3
"""Materialize only the frozen E1 children imported by a selected shard.
The generator never accepts an unresolved discovery roster."""
import json
import os
import sys
from prepare_e1_child import prepare, ROOT
from prepare_e1_twenty import EXTRA

def main():
    assert len(sys.argv) == 2
    shards = json.loads((ROOT / "e1-twenty-shards.json").read_text())
    pairs = [(c["family"], c["child"]) for g in shards for c in g["children"]]
    assert len(pairs) == len(set(pairs)) == 20
    assert set(pairs) == {tuple(p) for p in EXTRA}
    matches = [g for g in shards if g["root"] + ".lean" == sys.argv[1]]
    assert len(matches) == 1
    os.environ.setdefault("RAW40_MAX_REC_DEPTH", "1000000")
    for c in matches[0]["children"]:
        family, child = c["family"], c["child"]
        spec = json.loads((ROOT / f"e1-{family}-{child}-discovery.json").read_text())
        assert not spec["unresolved"]
        assert spec.get("bound", spec["baseBound"]) == c["bound"]
        prepare(family, child)

if __name__ == "__main__":
    main()

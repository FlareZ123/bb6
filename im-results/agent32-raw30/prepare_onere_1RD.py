#!/usr/bin/env python3
"""Materialize frozen 1RE/1RD hard-cut inputs, not accepted Covers."""
import json
import sys
from pathlib import Path
src, actual = map(Path, sys.argv[1:3])
j = json.loads(src.read_text())
assert j["counts"] == dict(nodes=725209,open=35387,ngram=32868,runs=2426,hard=93)
rows = j["rows"]
assert [r["i"] for r in rows] == list(range(93))
assert len({r["table"] for r in rows}) == 93
assert sorted(r["table"] for r in rows) == sorted(line.split()[1] for line in actual.read_text().splitlines())
proved = {41,49,58,59,79,91}
extra, blocks, late = [], [], []
def depth(d):
    return ":".join(map(str,d)) if isinstance(d,list) else str(d)
for r in rows:
    i,t = r["i"],r["table"]
    assert len(t)==36
    if i in proved:
        assert r["query"] is None and "certificate" not in r and t.count("---")==1
        mod = f"Raw30OneREOneRDR{i}"
        extra.append(f"{t} {mod} BB6.Agent32{mod} never")
    elif r["query"] is not None:
        assert t.count("---")==1 and "certificate" not in r
        late.append(f"{i}\t{t}\t{r['query']}")
    else:
        c=r["certificate"]
        blocks.append(f"{t} {c['w']} {depth(c['ld'])} {depth(c['rd'])}")
# The optimized block parameters may change, but never the exact ordered literals.
optimized = Path("OneREOneRD-blocks.tsv").read_text().splitlines()
assert len(optimized)==len(blocks)==75
assert [line.split()[0] for line in optimized]==[line.split()[0] for line in blocks]
assert all(len(line.split())==4 for line in optimized)
blocks = optimized
assert (len(extra),len(blocks),len(late))==(6,75,12)
assert max(r["query"] or 0 for r in rows)==3702
out=Path("onere-1RD-input")
out.mkdir(exist_ok=True)
for f,lines in [("extra-child.manifest",extra),("block-hard.manifest",blocks),("late-candidates.tsv",late)]:
    (out/f).write_text("\n".join(lines)+"\n")
print("Exact 93 hard rows matched: 6 manual, 75 block, 12 late")

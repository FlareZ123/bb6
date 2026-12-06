#!/usr/bin/env python3
"""Materialize frozen 1RE/1RF hard-cut inputs, not accepted Covers."""
import json
import sys
from pathlib import Path
src, actual = map(Path, sys.argv[1:3])
j = json.loads(src.read_text())
assert j["counts"] == dict(nodes=646417,open=32649,ngram=31291,runs=1292,hard=66)
rows = j["rows"]
assert [r["i"] for r in rows] == list(range(66))
assert len({r["table"] for r in rows}) == 66
assert sorted(r["table"] for r in rows) == sorted(line.split()[1] for line in actual.read_text().splitlines())
proved = {9:"Packets",16:"Packets",17:"Packets",38:"Unary",46:"Unary"}
extra, blocks, late = [], [], []
def depth(d):
    return ":".join(map(str,d)) if isinstance(d,list) else str(d)
for r in rows:
    i,t = r["i"],r["table"]
    assert len(t)==36 and t.count("---")==1
    if i in proved:
        assert r["query"] is None and "certificate" not in r
        mod = "Raw30OneREOneRF"+proved[i]
        extra.append(f"{t} {mod} BB6.Agent32{mod}.R{i} never")
    elif r["query"] is not None:
        assert "certificate" not in r
        late.append(f"{i}\t{t}\t{r['query']}")
    else:
        c=r["certificate"]
        blocks.append(f"{t} {c['w']} {depth(c['ld'])} {depth(c['rd'])}")
assert (len(extra),len(blocks),len(late))==(5,36,25)
assert max(r["query"] or 0 for r in rows)==5216
out=Path("onere-1RF-input")
out.mkdir(exist_ok=True)
for f,lines in [("extra-child.manifest",extra),("block-hard.manifest",blocks),("late-candidates.tsv",late)]:
    (out/f).write_text("\n".join(lines)+"\n")
print("Exact 66 hard rows matched: 5 manual, 36 block, 25 late")

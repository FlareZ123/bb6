"""Translate the saturated primitive pair-run witness to the existing MaskBiDFA checker."""
import json, sys
from collections import defaultdict
from pathlib import Path
from emit_mask import emit_data

table = "1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA---"
c = json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
assert c["ok"] and (c["n"], c["l"], c["r"]) == (8185, 133, 556)
D, E = [], []
for n, incoming in zip((c["l"], c["r"]), c["edge"]):
    d = [0] * (2*n)
    seen = {}
    e = defaultdict(set)
    for dst, entries in enumerate(incoming):
        for x in entries or []:
            src, bit = divmod(x, 2)
            assert src < n and dst < n
            assert x not in seen or seen[x] == dst
            seen[x] = dst
            d[x] = dst
            e[dst].add((bit, src))
    assert seen[0] == 0
    D.append(d)
    E.append(e)
S = {(2*q+b,l,r) for q,b,l,r in c["rows"]}
assert len(S) == c["n"] and (0,0,0) in S
# Independently verify the exact deterministic witness that will be emitted.
for s,l,r in S:
    w,d,n = table[3*s:3*s+3]
    assert w in "01"
    w,n = int(w),ord(n)-65
    if d == "R":
        p = D[0][2*l+w]
        assert (w,l) in E[0][p]
        assert all((2*n+b,p,j) in S for b,j in E[1][r])
    else:
        p = D[1][2*r+w]
        assert (w,r) in E[1][p]
        assert all((2*n+b,j,p) in S for b,j in E[0][l])
name = "Raw30ZeroLDOneREPairRun"
emit_data(Path("."),name,table,D,E,S)
p = Path(name+".lean")
p.write_text(p.read_text().replace("BB6.Agent32AsymNGram."+name,"BB6.Agent32Raw30ZeroLDOneREPairRun"))
print("deterministic certificate checked:",len(S),"joint states",sum(len(v) for e in E for v in e.values()),"edges")

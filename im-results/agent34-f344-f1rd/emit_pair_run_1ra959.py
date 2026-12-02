"""Translate the saturated primitive pair-run witness to the existing MaskBiDFA checker."""
import json, sys
from collections import defaultdict
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"agent32-raw59"))
from emit_mask import emit_data

table = "1RB0RC0LA0LF1LD0RA1LE---1RF0LB1LC1RA"
c = json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
assert c["ok"] and (c["n"], c["l"], c["r"]) == (12552, 791, 235)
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
name = "OneRA959"
out = Path(sys.argv[2])
out.mkdir(parents=True,exist_ok=True)
emit_data(out,name,table,D,E,S)
p = out/(name+".lean")
p.write_text(p.read_text().replace("BB6.Agent32AsymNGram."+name,"BB6.Agent34F344F1.OneRA959"))
print("deterministic certificate checked:",len(S),"joint states",sum(len(v) for e in E for v in e.values()),"edges")

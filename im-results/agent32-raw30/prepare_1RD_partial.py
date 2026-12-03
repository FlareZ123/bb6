#!/usr/bin/env python3
"""Materialize the exact 0RE/1RD hard-cut continuation input.

Run from im-results/agent32-raw30 (or provide the discovery JSON and output
directory). This deliberately DOES NOT claim that candidate block/late rows
are accepted Covers. Nine named original-source theorems are kernel-accepted. The files are inputs to the
existing block-pair / late-query / packed-cut import pipeline.
"""
import json
import sys
from pathlib import Path

src = Path(sys.argv[1]) if len(sys.argv)>1 else Path("discovery-46865799811/1RD.json")
out = Path(sys.argv[2]) if len(sys.argv)>2 else Path("1RD-partial")
out.mkdir(parents=True, exist_ok=True)
data = json.loads(src.read_text())
rows = data["rows"]
assert data["counts"]["hard"] == len(rows) == 93
assert [r["i"] for r in rows] == list(range(93))
assert len({r["table"] for r in rows}) == 93
proved = {
    17: ("Raw30ZeroREOneRD17", "BB6.Agent32Raw30ZeroREOneRD17", 47037758327),
    31: ("Raw30ZeroREOneRD3133Growth", "BB6.Agent32Raw30ZeroREOneRD3133Growth.Row31", 47062866234),
    33: ("Raw30ZeroREOneRD3133Growth", "BB6.Agent32Raw30ZeroREOneRD3133Growth.Row33", 47062866234),
    37: ("Raw30ZeroREOneRD37", "BB6.Agent32Raw30ZeroREOneRD37", 47050612400),
    45: ("Raw30ZeroREOneRD45", "BB6.Agent32Raw30ZeroREOneRD45", 47036803050),
    74: ("Raw30ZeroREOneRD74", "BB6.Agent32Raw30ZeroREOneRD74", 47016366895),
    77: ("Raw30ZeroREOneRD77", "BB6.Agent32Raw30ZeroREOneRD77", 47054895171),
    79: ("Raw30ZeroREOneRD79", "BB6.Agent32Raw30ZeroREOneRD79", 47054531046),
    90: ("Raw30ZeroREOneRD90", "BB6.Agent32Raw30ZeroREOneRD90", 47014839093),
}
def depth(x):
    return ":".join(map(str,x)) if isinstance(x,list) else str(x)
block = []
late = []
extra = []
open_rows = []
for r in rows:
    i,t = r["i"],r["table"]
    assert len(t)==36 and t.count("---")==r["holes"]
    if i in proved:
        assert r["query"] is None and "certificate" not in r
        mod,ns,run = proved[i]
        extra.append(f"{t} {mod} {ns} never")
    elif r["query"] is not None:
        assert r["holes"]==1
        late.append(f"{i}\t{t}\t{r['query']}")
    elif "certificate" in r:
        c=r["certificate"]
        block.append(f"{t} {c['w']} {depth(c['ld'])} {depth(c['rd'])}")
    else:
        open_rows.append(f"{i}\t{t}")
assert (len(extra),len(block),len(late),len(open_rows))==(9,45,39,0)
assert not open_rows
assert max(r['query'] or 0 for r in rows) == 13748
for name,lines in [
    ("extra-child.manifest",extra),("block-hard.manifest",block),
    ("late-candidates.tsv",late),("open-hard.tsv",open_rows),
]:
    (out/name).write_text("\n".join(lines)+("\n" if lines else ""))
(out/"README.md").write_text(
    "# Exact hard-cut continuation (not a Cover)\n\n"
    "93 original hard literals = 9 accepted manual proofs + 45 block candidates "
    "+ 39 late single-hole first-query candidates.\n\n"
    "Compile SweepPumping and the source modules (45Core before 45, 79Core before 79); "
    "import exact tables through extra-child.manifest. Replay block and late "
    "candidates through the original Lean checkers; do not treat these "
    "discovery records as accepted proofs. No unresolved manual rows remain; never use a placeholder axiom "
    "for an open-hard.tsv row. Full child and parent integration remain open.\n"
)
print("93 = 9 accepted source proofs + 45 block candidates + 39 late candidates")

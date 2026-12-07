#!/usr/bin/env python3
"""Reusable exact-one-stack discovery followed by independent RadixBiDFA emission."""
from pathlib import Path
import json
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"agent30-raw133-0la-neighbor"))
sys.path.insert(0,str(HERE.parent/"agent11-raw56-radix"))
from f17_pushdown import discover
from emit_radix import emit

def mirror(t):
    return t.translate(str.maketrans("LR","RL"))

def build(case,out):
    table,k,side=case["table"],case["window"],case["abstract_side"]
    assert side in ("left","right")
    dl,dr,counts,nfa,edges=discover(table if side=="left" else mirror(table),k)
    if side=="right":
        dl,dr=dr,dl
        counts=(counts[1],counts[0],*counts[2:])
    if "counts" in case:
        assert tuple(case["counts"])==counts,(case["name"],counts,case["counts"])
    ns="BB6.Agent30PDS"+case["name"]
    assert emit(table,dl,dr,out/("Agent30PDS"+case["name"]+".lean"),ns)==counts[2:]
    print(case["name"],counts,"NFA",nfa,edges,flush=True)
    return dict(case,counts=counts,nfa_nodes=nfa,nfa_edges=edges,left=dl,right=dr)

def main(spec,out):
    out.mkdir(parents=True,exist_ok=True)
    cases=json.loads(spec.read_text())
    records=[build(c,out) for c in cases]
    (out/"witnesses.json").write_text(json.dumps(records,indent=2)+"\n")
    imports="\n".join("import Agent30PDS"+c["name"] for c in cases)
    lines=[imports,"import HardRootChecks","","namespace BB6.Agent30PDSBatch",
        "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot",
        "set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
    for c in cases:
        name=c["name"]
        lines += [f"theorem cover{name} (B : Nat) : Cover (WeightedBound B) Agent30PDS{name}.table := by",
                  "  apply Cover.leaf","  intro m hm",f"  exact weighted_never B m (Agent30PDS{name}.never m hm)",
                  f"#print axioms cover{name}"]
    lines += ["end BB6.Agent30PDSBatch",""]
    (out/"Agent30PDSBatch.lean").write_text("\n".join(lines))
if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))

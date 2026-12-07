#!/usr/bin/env python3
"""Consume the exact accepted-probe residual roster with seventeen counter proofs.

The discovery replay uses only prior generated proofs and the new literal
counter bank. The generated Core checks the ordered table bank in Lean, and
the Source proves the whole child Cover, with no residual hypotheses.
"""
from __future__ import annotations

import argparse
import json
import shutil
from pathlib import Path

import dynamic_sweep_bank as dynamic
import generate_orbit_child as orbit
from generate_14v19_far import unique_file, install_bank
from compact_join import compact

PREFIX = "Box27Orbit14V19"
NS = "BB6.Agent49." + PREFIX
# Entries specify exact 12-slot codes, not a row number in a mutable artifact.
# -1 is the only unconstrained slot. Every table below has a NeverHalts proof.
ROWS = {
    (8,-1,11,24,13,13,14,19,6,12,15,4): ("Box27D14V19LeftCounter","r00"),
    (8,-1,11,24,13,13,14,19,22,12,11,4): ("Box27D14V19LeftCounter","r01"),
    (8,-1,11,24,13,13,14,19,22,12,15,4): ("Box27D14V19LeftCounter","r02"),
    (8,22,11,4,13,13,14,19,3,9,3,-1): ("Box27D14V19ShiftedCounter","r03"),
    (8,22,11,4,13,13,14,19,4,9,3,-1): ("Box27D14V19ShiftedCounter","r04"),
    (8,22,11,4,13,13,14,19,8,9,3,-1): ("Box27D14V19Counter","r05"),
    (8,22,11,4,13,13,14,19,8,9,15,-1): ("Box27D14V19Counter","r06"),
    (8,22,11,4,13,13,14,19,8,9,19,-1): ("Box27D14V19Counter","r07"),
    (8,24,11,1,13,13,14,19,3,9,4,-1): ("Box27D14V19ShiftedCounter","r08"),
    (8,24,11,1,13,13,14,19,4,9,4,-1): ("Box27D14V19ShiftedCounter","r09"),
    (8,24,11,1,13,13,14,19,8,9,4,-1): ("Box27D14V19Counter","r10"),
    (8,24,11,1,13,13,14,19,21,9,4,-1): ("Box27D14V19Counter","r11"),
    (8,24,11,4,13,13,14,19,3,9,4,-1): ("Box27D14V19ShiftedCounter","r12"),
    (8,24,11,4,13,13,14,19,4,9,4,-1): ("Box27D14V19ShiftedCounter","r13"),
    (8,24,11,4,13,13,14,19,8,9,4,-1): ("Box27D14V19Counter","r14"),
    (8,24,11,4,13,13,14,19,8,9,16,-1): ("Box27D14V19CapCounter",None),
    (8,24,11,4,13,13,14,19,21,9,4,-1): ("Box27D14V19Counter","r16"),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("probe",type=Path)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    rows=[tuple(x["row"]) for x in json.loads(unique_file(args.probe,"unresolved_rows.json").read_text())]
    assert len(rows)==len(ROWS)==17 and set(rows)==set(ROWS)
    base=list(orbit.KNOWN_ROWS)
    dyn=[tuple(x) for x in json.loads(unique_file(args.probe,"new_dynamic_rows.json").read_text())]
    assert [tuple(x) for x in json.loads(unique_file(args.probe,PREFIX+"KnownRows.json").read_text())]==base+dyn
    for p in args.probe.rglob("*.lean"):
        shutil.copy2(p,out/p.name)
    known=set(base+dyn)
    extra=[];entries=[];modules=[];success=[]
    for row in rows:
        module,v=ROWS[row]
        if module not in modules:
            modules.append(module)
        ns="BB6.Agent49."+module
        entry=f"fromNever B ({ns}.table .{v}) ({ns}.never .{v})" if v else f"fromNever B {ns}.table {ns}.never"
        for r,e in ((row,entry),(orbit.ef_conjugate(row),f"conjugate B ({entry})")):
            if r not in known:
                known.add(r);extra.append(r);entries.append(e)
        success.append(dict(row=row,module=module,variant=v))
    assert set(rows)<=known
    install_bank(out,modules,entries)
    orbit.KNOWN_ROWS=tuple(base+extra+dyn)
    def no_new_proofs(prefix,proofs,output):
        assert not proofs,"replay unexpectedly needed new dynamic proofs"
    dynamic.write_bank=no_new_proofs
    tree,bound=orbit.discover(14,7,19,str(out))
    assert [tuple(x) for x in json.loads((out/(PREFIX+"KnownRows.json")).read_text())]==list(orbit.KNOWN_ROWS)
    orbit.emit(14,7,19,tree,bound,out,dynamic=True)
    compact(out/(PREFIX+"Source.lean"))
    report=dict(original_rows=len(rows),open_rows=[],success=success,finite_leaf_bound=bound,
                all_closed=True,source_theorem=NS+".source_bound")
    (out/"complete-status.json").write_text(json.dumps(report,indent=2)+"\n")
    (out/"theorems.txt").write_text("\n".join([
        NS+".source_bound",NS+".bound",NS+"Bank.knownGood",
        *(f"BB6.Agent49.{mod}.{th}" for mod in modules for th in ("carry","arbitrary","never"))
    ])+"\n")
    print(json.dumps(report,indent=2),flush=True)


if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Receive F08/F23 using the accepted V9 and source-bound parent artifacts."""
import sys,json,hashlib
from pathlib import Path
import join5_ci as base
import grouped_ci as g
from split_far_bank import split
from join6_f05_ci import prepare05,merge
HERE=Path(__file__).resolve().parent
PINS=HERE/"join6-late-pins.json"

def main(inputs,merged,out,*folders):
    base.PINS.update(json.loads(PINS.read_text()))
    for key in ("join6v9","f08","f23"):
        base.fetch_pin(key,inputs/key)
    f05,f06,f1ra,f07,f02,f13,f11,f01,f21,f08,f23=folders
    prepare05(f05)
    split(f13/"21/Raw133A10F13X21Far009.lean")
    repair=json.loads((f11/"sentinel-repair.json").read_text())
    assert repair["producer_run"]==47276463215 and len(repair["repaired"])==24
    for name,pin in repair["repaired"].items():
        assert hashlib.sha256((f11/name).read_bytes()).hexdigest()==pin["repaired_sha256"]
    sources=[folder/m for folder in folders for m in base.IDS]
    prov=[base.PINS_FILE,PINS,Path(__file__),HERE/"split_far_bank.py",HERE/"join6_f05_ci.py",f11/"sentinel-repair.json",HERE/"f01_last_macro.cjs"]
    for move in base.IDS:
        if move!="18":
            directory,recipe=base.prepare(move)
            sources.append(directory);prov.append(recipe)
    base.run("python3","im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    base.run("node",HERE/"emit_ancestor.cjs",4)
    sources.append(HERE/"generated-ancestor4")
    merge(inputs,merged,3)
    names=["BB6.Agent10Raw133Join6V10."+x for x in ("f08_identity","f23_identity","checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=g.compile_sources([HERE/"Agent10Raw133Join6V10.lean"],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133F08","Agent10Raw133F23","Agent10Raw133F21Closed","Agent10Raw133F11"}<=set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT V10: 10 residual ordinary children; labelled mass 97656250",flush=True)
if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))

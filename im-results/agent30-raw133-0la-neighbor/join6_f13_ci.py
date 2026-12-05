#!/usr/bin/env python3
"""Receive the repaired F13 parent into the source-checked V5 cut."""
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g
from split_far_bank import split
from join6_f05_ci import prepare05, merge

HERE=Path(__file__).resolve().parent
def v6(f05,inputs,merged,out,f06,f1ra,f07,f02,f13):
    prepare05(f05)
    split(f13/"21/Raw133A10F13X21Far009.lean")
    sources=[folder/m for folder in (f05,f06,f1ra,f07,f02,f13) for m in base.IDS]
    prov=[base.PINS_FILE,HERE/"join6_f13_ci.py",HERE/"split_far_bank.py",HERE/"join6_f05_ci.py"]
    for move in base.IDS:
        if move!="18":
            directory,recipe=base.prepare(move)
            sources.append(directory);prov.append(recipe)
    base.run("python3","im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    base.run("node",HERE/"emit_ancestor.cjs",4)
    sources.append(HERE/"generated-ancestor4")
    merge(inputs,merged,2)
    names=["BB6.Agent10Raw133Join6V6."+x for x in ("checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=g.compile_sources([HERE/"Agent10Raw133Join6V6.lean"],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133Join5","Agent10Raw133F06","Agent10Raw133F1RA","Agent10Raw133F07","Agent10Raw133F02","Agent10Raw133F05Closed","Agent10Raw133F13"}<=set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT V6: 15 residual ordinary children; labelled mass 146484375",flush=True)

def v7(f05,inputs,merged,out,f06,f1ra,f07,f02,f13,f11):
    """Reuse the accepted V6 and F11 closures, checking all source identities."""
    base.fetch_pin("join6v6", inputs/"v6")
    base.fetch_pin("f11", inputs/"f11")
    prepare05(f05)
    split(f13/"21/Raw133A10F13X21Far009.lean")
    # Use the repaired source archive from the accepted parent run.
    import json,hashlib
    repair=json.loads((f11/"sentinel-repair.json").read_text())
    assert repair["producer_run"]==47276463215 and len(repair["repaired"])==24
    for name,pin in repair["repaired"].items():
        assert hashlib.sha256((f11/name).read_bytes()).hexdigest()==pin["repaired_sha256"]
    sources=[folder/m for folder in (f05,f06,f1ra,f07,f02,f13,f11) for m in base.IDS]
    prov=[base.PINS_FILE,HERE/"join6_f13_ci.py",HERE/"split_far_bank.py",
          HERE/"join6_f05_ci.py",f11/"sentinel-repair.json"]
    for move in base.IDS:
        if move!="18":
            directory,recipe=base.prepare(move)
            sources.append(directory);prov.append(recipe)
    base.run("python3","im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    base.run("node",HERE/"emit_ancestor.cjs",4)
    sources.append(HERE/"generated-ancestor4")
    merge(inputs,merged,2)
    names=["BB6.Agent10Raw133Join6V7."+x for x in ("f11_identity","checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=g.compile_sources([HERE/"Agent10Raw133Join6V7.lean"],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133Join5","Agent10Raw133F06","Agent10Raw133F1RA","Agent10Raw133F07","Agent10Raw133F02","Agent10Raw133F05Closed","Agent10Raw133F13","Agent10Raw133F11"}<=set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT V7: 14 residual ordinary children; labelled mass 136718750",flush=True)

if __name__=="__main__":
    if sys.argv[1]=="v7":
        v7(*(Path(x) for x in sys.argv[2:]))
    else:
        v6(*(Path(x) for x in sys.argv[1:]))

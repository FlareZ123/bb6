#!/usr/bin/env python3
"""Receive the six newly closed F05 tables and extend the exact six-hole
cut, retaining every previously accepted proof object.
Inputs are artifact manifests plus source reconstructions. All downstream
imports are checked against the exact source identities."""
import sys
import json
import shutil
from pathlib import Path
import join5_ci as base
import grouped_ci as g
from split_far_bank import split

HERE=Path(__file__).resolve().parent
REPAIRED=["02","03","06","07","09","12","15","16"]

def prepare05(src):
    for move in REPAIRED:
        old=src/move
        new=src/(move+"-new")
        base.run("node",HERE/"replay_grouped.cjs","f05",move,new,240)
        for f in old.glob("*Far*.lean"):
            assert f.read_bytes()==(new/f.name).read_bytes(),f
        shutil.rmtree(old)
        new.rename(old)
    split(src/"03/Raw133A10F05X03Far015.lean")

def merge(inputs,merged,count):
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,
             "--expected-manifests",count,"--output-dir",merged/"compiled",
             "--manifest",merged/"manifest.json")

def f05(src,inputs,merged,out):
    prepare05(src)
    merge(inputs,merged,6)
    names=["BB6.Agent10Raw133F05.remaining_closed","BB6.Agent10Raw133F05.cover"]
    data=g.compile_sources([HERE/"Agent10Raw133F05Closed.lean"],out,
        [src/m for m in base.IDS],base.bundle(merged),
        [HERE/"split_far_bank.py",HERE/"replay_grouped.cjs"],names,jobs=2)
    assert {"Agent10Raw133F05","F05SharedRegularProof","F05NineBitCounterProof",
            "F05NonzeroCarryProof","F05IndependentCountersProof","F05CoupledBudgetProof"}<=set(data["precompiled_core"]["reused_modules"])
    print("UNCONDITIONAL FIVE-HOLE COVER F05: zero residuals",flush=True)

def v5(src,inputs,merged,out,f06,f1ra,f07,f02):
    prepare05(src)
    sources=[folder/m for folder in (src,f06,f1ra,f07,f02) for m in base.IDS]
    prov=[base.PINS_FILE,HERE/"join6_f05_ci.py",HERE/"split_far_bank.py"]
    for move in base.IDS:
        if move!="18":
            directory,recipe=base.prepare(move)
            sources.append(directory);prov.append(recipe)
    base.run("python3","im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    base.run("node",HERE/"emit_ancestor.cjs",4)
    sources.append(HERE/"generated-ancestor4")
    merge(inputs,merged,2)
    names=["BB6.Agent10Raw133Join6V5."+x for x in ("checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=g.compile_sources([HERE/"Agent10Raw133Join6V5.lean"],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133Join5","Agent10Raw133F06","Agent10Raw133F1RA","Agent10Raw133F07","Agent10Raw133F02","Agent10Raw133F05Closed"}<=set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT V5: 16 residual ordinary children; labelled mass 156250000",flush=True)

if __name__=="__main__":
    {"f05":f05,"v5":v5}[sys.argv[1]](*(Path(x) for x in sys.argv[2:]))

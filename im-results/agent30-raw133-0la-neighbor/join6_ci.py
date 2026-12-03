#!/usr/bin/env python3
"""Consume accepted five-hole Covers in the exact six-hole receiving cut."""
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as grouped

HERE=Path(__file__).resolve().parent

def main(src,inputs,merged,out):
    base.fetch_pin("join5",inputs/"join5")
    base.fetch_pin("f06",inputs/"f06")
    sources=[src/m for m in base.IDS]
    prov=[base.PINS_FILE,HERE/"join6_ci.py"]
    for move in base.IDS:
        if move!="18":
            directory,recipe=base.prepare(move)
            sources.append(directory);prov.append(recipe)
    base.run("python3","im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    base.run("node",HERE/"emit_ancestor.cjs",4)
    sources.append(HERE/"generated-ancestor4")
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",2,
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    ns="BB6.Agent10Raw133Join6"
    names=[ns+"."+x for x in ("checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=grouped.compile_sources([HERE/"Agent10Raw133Join6.lean"],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133Join5","Agent10Raw133F06"}<=set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT: four closed ordinary children, one halting choice, 20 residual children; mass 195312500")

if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))

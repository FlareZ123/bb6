#!/usr/bin/env python3
"""Consume accepted five-hole Covers in the exact six-hole receiving cut."""
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as grouped

HERE=Path(__file__).resolve().parent

def main(src,inputs,merged,out,extra=None,f07=None,f02=None):
    if f02 is not None:
        assert extra is not None and f07 is not None
        base.fetch_pin("join6v3",inputs/"join6v3")
        base.fetch_pin("f02",inputs/"f02")
    elif f07 is not None:
        assert extra is not None
        base.fetch_pin("join6v2",inputs/"join6v2")
        base.fetch_pin("f07",inputs/"f07")
    elif extra is None:
        base.fetch_pin("join5",inputs/"join5")
        base.fetch_pin("f06",inputs/"f06")
    else:
        base.fetch_pin("join6",inputs/"join6")
        base.fetch_pin("f1ra",inputs/"f1ra")
    sources=[src/m for m in base.IDS]
    if extra is not None:
        sources.extend(extra/m for m in base.IDS)
    if f07 is not None:
        sources.extend(f07/m for m in base.IDS)
    if f02 is not None:
        sources.extend(f02/m for m in base.IDS)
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
    tag="Agent10Raw133Join6" if extra is None else "Agent10Raw133Join6V2"
    if f07 is not None:
        tag="Agent10Raw133Join6V3"
    if f02 is not None:
        tag="Agent10Raw133Join6V4"
    ns="BB6."+tag
    names=[ns+"."+x for x in ("checked","frontier_count","frontier_mass","frontier_exact","six_hole_cover_of_remaining")]
    data=grouped.compile_sources([HERE/(tag+".lean")],out,sources,base.bundle(merged),prov,names,jobs=2)
    assert {"Agent10Raw133Join5","Agent10Raw133F06"}<=set(data["precompiled_core"]["reused_modules"])
    if extra is None:
        print("SIX-HOLE CUT: four closed ordinary children, one halting choice, 20 residual children; mass 195312500")
    else:
        assert "Agent10Raw133F1RA" in data["precompiled_core"]["reused_modules"]
        if f07 is None:
            print("SIX-HOLE CUT V2: 19 residual children; mass 185546875")
        else:
            assert "Agent10Raw133F07" in data["precompiled_core"]["reused_modules"]
            if f02 is None:
                print("SIX-HOLE CUT V3: 18 residual children; mass 175781250")
            else:
                assert "Agent10Raw133F02" in data["precompiled_core"]["reused_modules"]
                print("SIX-HOLE CUT V4: 17 residual children; mass 166015625")

if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))

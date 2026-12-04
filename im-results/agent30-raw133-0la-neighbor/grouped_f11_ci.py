#!/usr/bin/env python3
"""F11-specific adapter around the unchanged exact grouped checker."""
import sys,json
from pathlib import Path
import grouped_ci as g
import join5_ci as base
HERE=Path(__file__).resolve().parent
def provenance(family,move):
    assert family=="f11"
    return g.PROV+[HERE/"replay_f11_grouped.cjs",HERE/"ancestor6_f11_discover.cjs",HERE/"ancestor6-recipes/f11/discovery-summary.json",HERE/"ancestor6-recipes/f11/extra-summary.json",Path("/tmp/grouped-src")/move/"recipe.json"]
g.provenance=provenance
def plan(src,core,inputs,github_output,discovery):
    src.mkdir(parents=True,exist_ok=True)
    branches={};shards=[]
    for move in g.IDS:
        directory=src/move
        base.run("node",HERE/"replay_f11_grouped.cjs",int(move),directory,discovery)
        data=json.loads((directory/"recipe.json").read_text())
        namespace="BB6.Agent10Raw133F11X"+move
        root="Raw133A10F11Branch"+move
        groups=[];current=[];size=0
        for path in sorted(directory.glob("*Far*.lean")):
            n=path.stat().st_size
            if current and (len(current)>=6 or size+n>400000):
                groups.append(current);current=[];size=0
            current.append(path.name);size+=n
        if current: groups.append(current)
        parts={}
        for i,group in enumerate(groups):
            part=f"{i:02}";parts[part]=group;shards.append({"move":move,"part":part})
        branches[move]={"root":root,"theorem":namespace+".child_cover","namespace":namespace,"parts":parts,"child":data["child"]}
    (src/"plan.json").write_text(json.dumps({"family":"f11","branches":branches},indent=2)+"\n")
    base.fetch_pin("00",inputs/"base");base.fetch_pin("reuse",inputs/"reuse")
    merged=inputs.parent/"merged"
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",2,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    g.compile_sources([HERE/"Raw133GroupedCore.lean"],core,[],base.bundle(merged),g.PROV,["BB6.Agent10FARReuse.never_of_choices"],jobs=2)
    with github_output.open("a") as out:
        out.write("shards="+json.dumps({"include":shards},separators=(",",":"))+"\n")
        out.write("branches="+json.dumps({"include":[{"move":m,"hasfar":bool(branches[m]["parts"])} for m in branches]},separators=(",",":"))+"\n")
def parent(src,inputs,merged,out):
    p=g.load(src)
    for move in g.IDS:base.assert_root(inputs/f"raw133-grouped-f11-child-{move}",p["branches"][move]["root"])
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",24,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    data=g.compile_sources([HERE/"Agent10Raw133F11.lean"],out,[src/m for m in g.IDS],base.bundle(merged),list(dict.fromkeys(x for m in g.IDS for x in provenance("f11",m))),["BB6.Agent10Raw133F11.children","BB6.Agent10Raw133F11.cover"],jobs=2)
    assert {p["branches"][m]["root"] for m in g.IDS}<=set(data["precompiled_core"]["reused_modules"])
    print("UNCONDITIONAL FIVE-HOLE COVER F11")
if __name__=="__main__":
    cmd=sys.argv[1]
    if cmd=="plan":plan(*(Path(x) for x in sys.argv[2:]))
    elif cmd=="shard":g.shard(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],sys.argv[5],Path(sys.argv[6]))
    elif cmd=="child":g.join_child(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],*(Path(x) for x in sys.argv[5:]))
    elif cmd=="parent":parent(*(Path(x) for x in sys.argv[2:]))
    else:raise SystemExit("unknown mode")

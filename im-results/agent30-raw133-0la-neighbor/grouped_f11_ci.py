#!/usr/bin/env python3
"""F11-specific adapter around the unchanged exact grouped checker."""
import sys,json,re,hashlib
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
def repair_plan(src,github_output):
    """Repair only the unused malformed sentinel in the frozen source archive.
    Do not regenerate discovery or modify any of the accepted FAR bank sources.
    """
    plan=g.load(src)
    assert plan["family"]=="f11" and set(plan["branches"])==set(g.IDS)
    branches=plan["branches"]
    repaired={}
    for move in g.IDS:
        path=src/move/("Raw133A10F11X"+move+"Base.lean")
        original=path.read_text()
        parent=re.findall(r"^def parent : PartialMachine := (.*)$",original,re.M)
        target=re.findall(r"^def targetTable : PartialMachine := (.*)$",original,re.M)
        assert len(parent)==len(target)==1 and "NaN" in target[0] and "NaN" not in parent[0],path
        before=hashlib.sha256(path.read_bytes()).hexdigest()
        fixed=original.replace("def targetTable : PartialMachine := "+target[0],
                               "def targetTable : PartialMachine := "+parent[0],1)
        assert "NaN" not in fixed,path
        path.write_text(fixed)
        repaired[str(path.relative_to(src))]={"original_sha256":before,
            "repaired_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
    # A stray malformed value outside the exact repaired declaration is fatal.
    for path in src.rglob("*.lean"):
        assert not re.search(r"\bNaN\b",path.read_text()),path
    (src/"sentinel-repair.json").write_text(json.dumps({
        "producer_run":47276463215,"repaired":repaired},indent=2)+"\n")
    with github_output.open("a") as out:
        out.write('shards={"include":[]}\n')
        out.write("branches="+json.dumps({"include":[{"move":m,"hasfar":bool(branches[m]["parts"])} for m in g.IDS]},separators=(",",":"))+"\n")
    print("Repaired 24 unused sentinel declarations; retained all FAR sources.",flush=True)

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
    elif cmd=="repair-plan":repair_plan(*(Path(x) for x in sys.argv[2:]))
    elif cmd=="shard":g.shard(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],sys.argv[5],Path(sys.argv[6]))
    elif cmd=="child":g.join_child(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],*(Path(x) for x in sys.argv[5:]))
    elif cmd=="parent":parent(*(Path(x) for x in sys.argv[2:]))
    else:raise SystemExit("unknown mode")

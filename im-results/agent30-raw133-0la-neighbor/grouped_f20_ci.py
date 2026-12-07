#!/usr/bin/env python3
"""Replay F20 without repeating discovery; reuse the shared FAR proof checker."""
import sys,json,hashlib,zipfile,os
from pathlib import Path
import grouped_ci as g
import join5_ci as base
HERE=Path(__file__).resolve().parent
PINS=HERE/"f20-discovery-pins.json"
SRC=Path("/tmp/grouped-src")
def provenance(family,move):
    assert family=="f20"
    return g.PROV+[HERE/"replay_f20_grouped.cjs",HERE/"ancestor6_f11_discover.cjs",Path(__file__),PINS,
                   SRC/"frozen/discovery"/(move+".json"),HERE/"ancestor6-recipes/f20/targeted.json",SRC/move/"recipe.json"]
g.provenance=provenance
def fetch_frozen(src):
    pins=json.loads(PINS.read_text())
    repo=os.environ["GITHUB_REPOSITORY"]
    for key,pin in pins.items():
        def api(s):
            return json.loads(base.run("gh","api",f"repos/{repo}/{s}",stdout=-1).stdout)
        run=api(f"actions/runs/{pin['run']}")
        meta=api(f"actions/artifacts/{pin['artifact']}")
        assert run["conclusion"]=="success" and not meta["expired"]
        assert meta["workflow_run"]["id"]==pin["run"] and meta["digest"]=="sha256:"+pin["sha256"]
        dest=src/"frozen"/key
        dest.mkdir(parents=True,exist_ok=True)
        archive=dest.parent/(key+".zip")
        with archive.open("wb") as stream:
            base.run("gh","api",f"repos/{repo}/actions/artifacts/{pin['artifact']}/zip",stdout=stream)
        assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin["sha256"]
        with zipfile.ZipFile(archive) as z:
            assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in z.namelist())
            z.extractall(dest)
        archive.unlink()
    assert sorted(p.stem for p in (src/"frozen/discovery").glob("[0-9][0-9].json"))==g.IDS
def plan(src,core,inputs,github_output):
    assert src==SRC
    src.mkdir(parents=True,exist_ok=True)
    fetch_frozen(src)
    branches={};shards=[]
    for move in g.IDS:
        directory=src/move
        base.run("node",HERE/"replay_f20_grouped.cjs",int(move),directory,src/"frozen/discovery")
        data=json.loads((directory/"recipe.json").read_text())
        namespace="BB6.Agent10Raw133F20X"+move
        root="Raw133A10F20Branch"+move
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
        suffix=".child_cover_of_residuals" if data["residual"] else ".child_cover"
        branches[move]={"root":root,"theorem":namespace+suffix,"namespace":namespace,"parts":parts,"child":data["child"]}
    (src/"plan.json").write_text(json.dumps({"family":"f20","branches":branches},indent=2)+"\n")
    base.fetch_pin("00",inputs/"base");base.fetch_pin("reuse",inputs/"reuse")
    merged=inputs.parent/"merged"
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",2,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    g.compile_sources([HERE/"Raw133GroupedCore.lean"],core,[],base.bundle(merged),g.PROV,["BB6.Agent10FARReuse.never_of_choices"],jobs=2)
    with github_output.open("a") as out:
        out.write("shards="+json.dumps({"include":shards},separators=(",",":"))+"\n")
        out.write("branches="+json.dumps({"include":[{"move":m,"hasfar":bool(branches[m]["parts"])} for m in branches]},separators=(",",":"))+"\n")
    print("SHARDS",len(shards),"BRANCHES",len(branches),flush=True)
def parent(src,inputs,merged,out):
    p=g.load(src)
    assert p["family"]=="f20" and set(p["branches"])==set(g.IDS)
    for move in g.IDS:base.assert_root(inputs/f"raw133-grouped-f20-child-{move}",p["branches"][move]["root"])
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",24,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    data=g.compile_sources([HERE/"Agent10Raw133F20.lean"],out,[src/m for m in g.IDS],base.bundle(merged),list(dict.fromkeys(x for m in g.IDS for x in provenance("f20",m))),["BB6.Agent10Raw133F20.children","BB6.Agent10Raw133F20.cover_of_remaining"],jobs=2)
    assert {p["branches"][m]["root"] for m in g.IDS}<=set(data["precompiled_core"]["reused_modules"])
    print("CONDITIONAL FIVE-HOLE COVER F20")
if __name__=="__main__":
    cmd=sys.argv[1]
    if cmd=="plan":plan(*(Path(x) for x in sys.argv[2:]))
    elif cmd=="shard":g.shard(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],sys.argv[5],Path(sys.argv[6]))
    elif cmd=="child":g.join_child(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],*(Path(x) for x in sys.argv[5:]))
    elif cmd=="parent":parent(*(Path(x) for x in sys.argv[2:]))
    else:raise SystemExit("unknown mode")

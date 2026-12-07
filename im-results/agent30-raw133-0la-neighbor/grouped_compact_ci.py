#!/usr/bin/env python3
"""Generic exact receiving adapter for compact local sibling discovery."""
import sys,json,re,base64,zlib,hashlib
from pathlib import Path
import grouped_ci as g
import join5_ci as base
HERE=Path(__file__).resolve().parent
SRC=Path("/tmp/grouped-src")
def config(family):
    path=HERE/"ancestor6-recipes"/family/"compact.json"
    encoded=path.with_suffix(".json.b64")
    if encoded.is_file():
        payload=zlib.decompress(base64.b64decode(encoded.read_text()))
        expected=path.with_suffix(".json.sha256").read_text().strip()
        assert hashlib.sha256(payload).hexdigest()==expected,(family,"compact recipe digest")
        if path.is_file():
            assert path.read_bytes()==payload
        else:
            path.write_bytes(payload)
    return path
def provenance(family,move):
    return g.PROV+[HERE/"replay_compact.cjs",Path(__file__),config(family),SRC/move/"recipe.json"]
g.provenance=provenance
def plan(family,src,core,inputs,github_output):
    assert src==SRC
    cfg=json.loads(config(family).read_text());tag=family.upper()
    src.mkdir(parents=True,exist_ok=True)
    branches={};shards=[];remaining=[];refinements=[]
    for move in g.IDS:
        directory=src/move
        base.run("node",HERE/"replay_compact.cjs",family,int(move),directory)
        data=json.loads((directory/"recipe.json").read_text())
        remaining.extend(data["residual"]);refinements.extend(data["refinements"])
        namespace=f"BB6.Agent10Raw133{tag}X"+move
        root=f"Raw133A10{tag}Branch"+move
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
        branches[move]={"root":root,"theorem":namespace+suffix,"namespace":namespace,"parts":parts,"child":data["child"],"residual":data["residual"]}
    assert remaining==cfg["remaining"] and refinements==[x[0] for x in cfg["extra"]], (remaining,refinements)
    (src/"plan.json").write_text(json.dumps({"family":family,"branches":branches},indent=2)+"\n")
    base.fetch_pin("00",inputs/"base");base.fetch_pin("reuse",inputs/"reuse")
    merged=inputs.parent/"merged"
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",2,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    g.compile_sources([HERE/"Raw133GroupedCore.lean"],core,[],base.bundle(merged),g.PROV,["BB6.Agent10FARReuse.never_of_choices"],jobs=2)
    with github_output.open("a") as out:
        out.write("shards="+json.dumps({"include":shards},separators=(",",":"))+"\n")
        out.write("branches="+json.dumps({"include":[{"move":m,"hasfar":bool(branches[m]["parts"])} for m in branches]},separators=(",",":"))+"\n")
    print("SHARDS",len(shards),"BRANCHES",len(branches),"RESIDUALS",len(remaining),flush=True)
def parent(src,inputs,merged,out):
    p=g.load(src);family=p["family"];tag=family.upper()
    cfg=json.loads(config(family).read_text())
    for move in g.IDS:base.assert_root(inputs/f"raw133-grouped-{family}-child-{move}",p["branches"][move]["root"])
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",24,"--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    namespace=f"BB6.Agent10Raw133{tag}"
    suffix=".cover_of_remaining" if cfg["remaining"] else ".cover"
    data=g.compile_sources([HERE/f"Agent10Raw133{tag}.lean"],out,[src/m for m in g.IDS],base.bundle(merged),list(dict.fromkeys(x for m in g.IDS for x in provenance(family,m))),[namespace+".children",namespace+suffix],jobs=2)
    assert {p["branches"][m]["root"] for m in g.IDS}<=set(data["precompiled_core"]["reused_modules"])
    print("EXACT SIBLING COVER",family,"RESIDUALS",len(cfg["remaining"]))
if __name__=="__main__":
    cmd=sys.argv[1]
    if cmd=="plan":plan(sys.argv[2],*(Path(x) for x in sys.argv[3:]))
    elif cmd=="shard":g.shard(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],sys.argv[5],Path(sys.argv[6]))
    elif cmd=="child":g.join_child(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],*(Path(x) for x in sys.argv[5:]))
    elif cmd=="parent":parent(*(Path(x) for x in sys.argv[2:]))
    else:raise SystemExit("unknown mode")

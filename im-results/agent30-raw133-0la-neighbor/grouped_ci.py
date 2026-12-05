#!/usr/bin/env python3
"""Shard shared FAR banks and consume each exact receiving child independently."""
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
import join5_ci as base

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
A5=["08","10","13","14"]
A5_REST=["01","07","19"]
def is_a5(family): return family in ("a5","a5-rest")
IDS=[f"{i:02}" for i in range(24)]
PROV=[HERE/x for x in ("ancestor5.cjs","emit_ancestor.cjs","discover.cjs","grouped_far.cjs","replay_grouped.cjs")]
ALLOWED={"propext","Classical.choice","Quot.sound"}

def provenance(family,move):
    directory="ancestor5-recipes" if is_a5(family) else "ancestor6-1ra-recipes" if family=="f1ra" else "ancestor6-recipes/"+family
    return PROV+[HERE/directory/(move+".json")]+([] if is_a5(family) else [HERE/"ancestor6_1ra.cjs"])

def compile_sources(roots,out,source_dirs,precompiled,provenance_inputs,theorems=(),jobs=4):
    out.mkdir(parents=True,exist_ok=True)
    manifest,objects=precompiled
    cmd=["python3","tools/lean_compile_closure.py",*roots,"--workdir",out/"compiled",
         "--manifest",out/"manifest.json","--precompiled-manifest",manifest,"--precompiled-dir",objects,
         "--jobs",jobs]
    if theorems:
        cmd+=["--theorem",theorems[-1]]
    for path in source_dirs:
        cmd+=["--source-root",path]
    for path in provenance_inputs:
        cmd+=["--provenance-input",path]
    log=out/"compile.log"
    with log.open("w") as stream:
        p=subprocess.Popen([str(x) for x in cmd],cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        for line in p.stdout:
            print(line,end="",flush=True);stream.write(line)
        if p.wait():
            raise SystemExit(p.returncode)
    base.audit(log,theorems)
    data=json.loads((out/"manifest.json").read_text())
    assert {p.stem for p in roots}<={x["module"] for x in data["roots"]}
    return data

def plan(family,src,core,inputs,github_output):
    assert family in ("a5","a5-rest","f1ra","f06","f07","f13","f02","f05","f01","f03","f21")
    src.mkdir(parents=True,exist_ok=True)
    branches={}
    shards=[]
    for move in A5 if family=="a5" else A5_REST if family=="a5-rest" else IDS:
        directory=src/move
        base.run("node",HERE/"replay_grouped.cjs","a5" if is_a5(family) else family,int(move),directory,0 if is_a5(family) else 240)
        data=json.loads((directory/"recipe.json").read_text())
        if is_a5(family):
            name="Raw133A30A5Branch"+move
            assert (directory/(name+".lean")).read_bytes()==(HERE/(name+".lean")).read_bytes()
            root=base.root_module(move)
            theorem=f"BB6.Agent30Raw133A5X{move}.child_cover"
            namespace=f"BB6.Agent30Raw133A5X{move}"
        else:
            expected = {"10": ["1RB0LF1RC---0RD0RE1LE1RC0LA0LD1LA0LC"], "15": ["1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC"]}.get(move, []) if family == "f02" else []
            if family=="f01":
                expected=["1RB0LF1RC0RE0RD1RA1LE---0LA0RA1RA0LB"] if move=="18" else []
            if family=="f03":
                roster=json.loads((HERE/"ancestor6-recipes/f03/summary.json").read_text())
                expected=roster["branches"][int(move)]["remaining"]
            if family=="f21":
                expected=json.loads((HERE/"ancestor6-recipes/f21"/(move+".json")).read_text())["residual"]
            if family=="f05":
                roster=json.loads((HERE/"ancestor6-recipes/f05/summary.json").read_text())
                expected=roster["branches"][int(move)]["residual"]
            assert data["residual"] == expected, data
            tag={"f1ra":"F1RA","f06":"F06","f07":"F07","f13":"F13","f02":"F02","f05":"F05","f01":"F01","f03":"F03","f21":"F21"}[family]
            agent=30 if family in ("f01","f03") else 10
            root=f"Raw133A{agent}{tag}Branch"+move
            namespace=f"BB6.Agent{agent}Raw133{tag}X{move}"
            theorem=namespace+(".child_cover_of_remaining" if family=="f05" and move in ("02","12","15","16") else ".child_cover_of_residuals" if (family=="f01" and move=="18") or (family in ("f03","f21") and expected) else ".child_cover")
        bank=sorted(directory.glob("*Far*.lean"))
        groups=[]
        current=[]
        size=0
        for path in bank:
            n=path.stat().st_size
            if current and (len(current)>=6 or size+n>400000):
                groups.append(current);current=[];size=0
            current.append(path.name);size+=n
        if current:
            groups.append(current)
        parts={}
        for i,group in enumerate(groups):
            part=f"{i:02}"
            parts[part]=group
            shards.append({"move":move,"part":part})
        branches[move]={"root":root,"theorem":theorem,"namespace":namespace,"parts":parts,"child":data["child"]}
    (src/"plan.json").write_text(json.dumps({"family":family,"branches":branches},indent=2)+"\n")
    base.fetch_pin("00",inputs/"base")
    base.fetch_pin("reuse",inputs/"reuse")
    merged=inputs.parent/"merged"
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",2,
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    compile_sources([HERE/"Raw133GroupedCore.lean"],core,[],base.bundle(merged),PROV,
                    ["BB6.Agent10FARReuse.never_of_choices"],jobs=2)
    with github_output.open("a") as out:
        out.write("shards="+json.dumps({"include":shards},separators=(",",":"))+"\n")
        out.write("branches="+json.dumps({"include":[{"move":m,"hasfar":bool(branches[m]["parts"])} for m in branches]},separators=(",",":"))+"\n")
    print("SHARDS",len(shards),"BRANCHES",len(branches),flush=True)

def load(src):
    return json.loads((src/"plan.json").read_text())

def shard(src,core,move,part,out):
    p=load(src)
    b=p["branches"][move]
    roots=[src/move/x for x in b["parts"][part]]
    names=[]
    for path in roots:
        names += [b["namespace"]+"."+x for x in re.findall(r"^#print axioms (sharedChecked\d+)$",path.read_text(),re.M)]
    assert names,roots
    compile_sources(roots,out,[src/move],base.bundle(core),provenance(p["family"],move),names)

def join_child(src,core,move,inputs,merged,out):
    p=load(src);b=p["branches"][move]
    inputs.mkdir(parents=True,exist_ok=True)
    for part,files in b["parts"].items():
        name=f"raw133-grouped-{p['family']}-{move}-shard-{part}"
        data=json.loads((inputs/name/"manifest.json").read_text())
        assert {Path(f).stem for f in files}=={x["module"] for x in data["roots"]},(name,files)
    shutil.copytree(core,inputs/"core")
    count=len(b["parts"])+1
    if is_a5(p["family"]) and move in ("08","10"):
        base.fetch_pin("xor",inputs/"xor");count+=1
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",count,
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    root=(HERE if is_a5(p["family"]) else src/move)/(b["root"]+".lean")
    data=compile_sources([root],out,[src/move],base.bundle(merged),provenance(p["family"],move),[b["theorem"]],jobs=4)
    expected={Path(x).stem for files in b["parts"].values() for x in files}
    reused=set(data["precompiled_core"]["reused_modules"])
    assert expected<=reused,("unconsumed FAR banks",sorted(expected-reused))
    print("CHECKED EXACT CHILD",move,b["child"],b["theorem"],flush=True)

def join_parent(src,inputs,merged,out):
    p=load(src);family=p["family"]
    assert family in ("f1ra","f06","f07","f13","f02","f05","f01","f03","f21")
    tag={"f1ra":"F1RA","f06":"F06","f07":"F07","f13":"F13","f02":"F02","f05":"F05","f01":"F01","f03":"F03","f21":"F21"}[family]
    for move in IDS:
        directory=inputs/f"raw133-grouped-{family}-child-{move}"
        base.assert_root(directory,p["branches"][move]["root"])
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",24,
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    agent=30 if family in ("f01","f03") else 10
    theorem=f"BB6.Agent{agent}Raw133{tag}."+("cover_of_remaining" if family in ("f05","f01","f03","f21") else "cover")
    sources=[src/m for m in IDS]
    prov=[x for m in IDS for x in provenance(family,m)]
    data=compile_sources([HERE/f"Agent{agent}Raw133{tag}.lean"],out,sources,base.bundle(merged),list(dict.fromkeys(prov)),[f"BB6.Agent{agent}Raw133{tag}.children",theorem],jobs=2)
    assert {p["branches"][m]["root"] for m in IDS}<=set(data["precompiled_core"]["reused_modules"])
    print("CONDITIONAL FIVE-HOLE COVER",family,"6 residuals" if family=="f05" else "1 residual" if family=="f01" else "12 residuals" if family=="f03" else "5 residuals" if family=="f21" else "0 residuals")

if __name__=="__main__":
    cmd=sys.argv[1]
    if cmd=="plan":
        plan(sys.argv[2],*(Path(x) for x in sys.argv[3:]))
    elif cmd=="shard":
        shard(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],sys.argv[5],Path(sys.argv[6]))
    elif cmd=="child":
        join_child(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],*(Path(x) for x in sys.argv[5:]))
    elif cmd=="parent":
        join_parent(*(Path(x) for x in sys.argv[2:]))
    else: raise SystemExit("unknown mode")

#!/usr/bin/env python3
"""Resume an interrupted Raw46 packed shard without rebuilding accepted shards.

Only the original source artifact and original plan are used. Divide a missing
shard into import-closed subtrees, check them independently, then reassemble
the original shard manifest and invoke the original final assembly checker.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from assemble_packed_parent import BASE, download, extract, list_artifacts, require, sha, exact_axioms

HERE = Path(__file__).resolve().parent
PARTS = 8

def read(p):
    return json.loads(p.read_text())

def write(p, data):
    p.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")

def split_missing(plan, q, missing):
    deps, costs = plan["modules"], plan["costs"]
    nodes = set(sum((q["shards"][i] for i in missing), []))
    roots = sorted(nodes - {d for n in nodes for d in deps[n]})
    def collect(n):
        return [v for d in deps[n] for v in collect(d)] + [n]
    groups, deferred = [], []
    target = max(1, sum(costs[n] for n in nodes) // (2*PARTS))
    def split(n):
        members = collect(n)
        require(set(members) <= nodes, "missing-shard component not import closed")
        cost = sum(costs[v] for v in members)
        if cost <= target or not deps[n]:
            groups.append((cost, members))
        else:
            for d in deps[n]:
                split(d)
            deferred.append(n)
    for n in roots:
        split(n)
    parts = [[] for _ in range(PARTS)]
    loads = [0]*PARTS
    for cost, members in sorted(groups, key=lambda g: (-g[0], g[1][-1])):
        i = min(range(PARTS), key=lambda i: loads[i])
        parts[i].extend(members)
        loads[i] += cost
    sequence = sum(parts, []) + deferred
    require(len(sequence) == len(set(sequence)) == len(nodes) and set(sequence) == nodes,
            "recovery partition is not an exact disjoint cover")
    for group in parts:
        done = set()
        for n in group:
            require(set(deps[n]) <= done, "recovery component has external generated imports")
            done.add(n)
    done = set(sum(parts, []))
    for n in deferred:
        require(set(deps[n]) <= done, "deferred modules not topologically ordered")
        done.add(n)
    return parts, deferred, loads

def fetch_named(artifacts, name, work, dest):
    matches = [a for a in artifacts if a["name"] == name]
    require(len(matches) == 1, f"expected one artifact {name}; found {len(matches)}")
    a = matches[0]
    digest = a["digest"].removeprefix("sha256:")
    extract(download(work, a["id"], digest), dest)

def original_source(work, run, mv, branch, pin):
    meta, arts = list_artifacts(run)
    require(meta["conclusion"] in ("failure", "cancelled", "timed_out"), "not an interrupted run")
    require("raw46PackedShard" in meta["display_title"], "not a packed-shard producer")
    fetch_named(arts, f"raw46-shard-source-{mv}-k{branch}", work, work/"source")
    src = work/"source"
    subprocess.run(["sha256sum", "-c", "PLAN_SHA256SUMS"], cwd=src,
                   stdout=subprocess.DEVNULL, check=True)
    p = src/f"packed-{mv}-{branch}"
    require((p/"source-ref.txt").read_text().strip() == pin, "source pin mismatch")
    plan = read(p/"plan.json")
    q = read(p/"shard-plan.json")
    spec = importlib.util.spec_from_file_location("partitioner",
        HERE.parent/"agent1-multiparent-cut/raw19-0la-0rd/build_mixed.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    expected = mod.partition(plan,12)
    files = sorted(p.glob("*.lean")) + sorted((src/"new").glob("*.lean"))
    source_digest = hashlib.sha256("".join(f"{f.name}:{sha(f)}\n" for f in files).encode()).hexdigest()
    expected["source_digest"] = source_digest
    require(expected == q, "original partition or source digest mismatch")
    found = {i for i in range(12) if any(a["name"] == f"raw46-shard-{mv}-k{branch}-{i}" for a in arts)}
    missing = sorted(set(range(12))-found)
    require(missing, "all shards already exist; do not use recovery")
    parts, deferred, loads = split_missing(plan,q,missing)
    print(f"missing shards {missing}; recovery costs {loads}; {len(deferred)} deferred",flush=True)
    return src, p, plan, q, arts, found, missing, parts, deferred

def env_for(work,src,p):
    for ident,digest,dirname in BASE:
        extract(download(work,ident,digest),work/dirname)
    path = [p,src/"new",work/"packed",work/"accepted"/"tmp"/"a46-raw13",work/"bulkdeps"]
    require(all(x.is_dir() for x in path),"base import directories missing")
    return dict(os.environ,LEAN_PATH=":".join(map(str,path)))

def compile_modules(p,plan,todo,done,env):
    for n in todo:
        require(re.fullmatch(r"[A-Za-z0-9_]+",n),f"invalid generated module {n}")
        require(set(plan["modules"][n]) <= done, f"unavailable imports for {n}")
        print(f"compile {n} cost {plan['costs'][n]}",flush=True)
        log=p/(n+".log")
        with log.open("w") as stream:
            proc=subprocess.run(["lean","-j1","-o",n+".olean",n+".lean"],cwd=p,env=env,
                                stdout=stream,stderr=subprocess.STDOUT)
        if proc.returncode:
            print(log.read_text(),flush=True)
            proc.check_returncode()
        require((p/(n+".olean")).stat().st_size>0,f"empty object {n}")
        done.add(n)
        print(f"checked {n}",flush=True)

def copy_objects(p, folder, expected, receipt, source_digest):
    data=read(folder/receipt)
    require(data["source_digest"]==source_digest and set(data["objects"])==set(expected),
            f"receipt mismatch {receipt}")
    for n,digest in data["objects"].items():
        obj=folder/(n+".olean")
        require(sha(obj)==digest,f"object hash mismatch {n}")
        require(not (p/(n+".olean")).exists(),f"duplicate object {n}")
        shutil.copy2(obj,p/(n+".olean"))
        shutil.copy2(folder/(n+".log"),p/(n+".log"))
    return data

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--work",type=Path,required=True)
    a.add_argument("--prior",type=int,required=True)
    a.add_argument("--mv",choices=["0LE","1LA","1LE","1RE","0RE","1RA"],required=True)
    a.add_argument("--branch",type=int,choices=range(24),required=True)
    a.add_argument("--pin",required=True)
    a.add_argument("--stage",required=True)
    a.add_argument("--parts",type=Path)
    args=a.parse_args()
    require(re.fullmatch("[0-9a-f]{40}",args.pin),"exact old source pin required")
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    mv,branch=args.mv,args.branch
    src,p,plan,q,arts,found,missing,parts,deferred=original_source(work,args.prior,mv,branch,args.pin)
    env=env_for(work,src,p)
    source_digest=q["source_digest"]
    if args.stage!="assembly":
        i=int(args.stage)
        require(0<=i<PARTS,"invalid recovery part")
        todo=parts[i]
        compile_modules(p,plan,todo,set(),env)
        out=work/"part"
        out.mkdir()
        write(out/"part.json",{"part":i,"source_digest":source_digest,
              "objects":{n:sha(p/(n+".olean")) for n in todo}})
        for n in todo:
            for suffix in [".olean",".log"]:
                shutil.copy2(p/(n+suffix),out/(n+suffix))
        return
    require(args.parts is not None,"missing recovered parts directory")
    for i in sorted(found):
        folder=work/f"old-shard-{i}"
        fetch_named(arts,f"raw46-shard-{mv}-k{branch}-{i}",work,folder)
        receipt=f"shard-{i}.json"
        data=copy_objects(p,folder,q["shards"][i],receipt,source_digest)
        require(data["shard"]==i,"old shard index mismatch")
        shutil.copy2(folder/receipt,p/receipt)
    for i,todo in enumerate(parts):
        folder=args.parts/f"raw46-recovery-part-{i}"
        data=copy_objects(p,folder,todo,"part.json",source_digest)
        require(data["part"]==i,"recovery part index mismatch")
    done=set(sum(parts,[]))
    compile_modules(p,plan,deferred,done,env)
    require(done==set(sum((q["shards"][i] for i in missing),[])),"incomplete recovered original shards")
    for i in missing:
        write(p/f"shard-{i}.json",{"shard":i,"source_digest":source_digest,
              "objects":{n:sha(p/(n+".olean")) for n in q["shards"][i]}})
    subprocess.run(["python",str(HERE/"compile_packed_shard.py"),str(p),"assembly","--shards","12"],
                   env=env,check=True)
    name=f"R46{mv}K{branch}Root"
    exact_axioms((p/(name+".log")).read_text(),f"BB6.Agent12Packed.R46{mv}K{branch}.cover")
    with (p/"SHA256SUMS").open("w") as out:
        subprocess.run(["sha256sum",*sorted(x.name for x in p.glob("*.lean")),
                        *sorted(x.name for x in p.glob("*.olean")),"plan.json","source-ref.txt"],
                       cwd=p,stdout=out,check=True)
    print(f"PASS: branch {mv}/{branch}; reused {len(found)} original checked shards",flush=True)

if __name__=="__main__":
    main()

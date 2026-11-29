#!/usr/bin/env python3
"""Build an exact dependency closure in a generated proof DAG."""
import argparse,concurrent.futures,json,subprocess,os,time
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument("proof",type=Path)
ap.add_argument("root")
ap.add_argument("--jobs",type=int,default=2)
ap.add_argument("--resume",action="store_true",help="reuse objects from this unchanged generated proof directory")
a=ap.parse_args()
p=a.proof.resolve(); plan=json.loads((p/"plan.json").read_text());deps=plan["modules"]
needed=set()
def visit(x):
    if x in needed:return
    needed.add(x)
    for y in deps[x]:visit(y)
visit(a.root)
deps={x:y for x,y in deps.items() if x in needed}
done={x for x in deps if a.resume and (p/(x+".olean")).exists()};pending=set(deps)-done
env=os.environ.copy();env["LEAN_PATH"]=env.get("LEAN_PATH","")+os.pathsep+str(p)
def compile(x):
    with (p/(x+".log")).open("w") as log:
        subprocess.run(["lean","-j1","-o",str(p/(x+".olean")),str(p/(x+".lean"))],stdout=log,stderr=subprocess.STDOUT,env=env,check=True)
    return x
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
    active={}
    while pending or active:
        for x in sorted(pending):
            if len(active)>=a.jobs:break
            if set(deps[x])<=done:
                active[pool.submit(compile,x)]=x;pending.remove(x)
        if not active:raise RuntimeError("dependency cycle")
        complete,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in complete:
            x=active.pop(f)
            try:f.result()
            except Exception:
                print((p/(x+".log")).read_text(),flush=True)
                raise
            done.add(x)
            if len(done)%20==0:print("progress",len(done),len(deps),time.strftime("%H:%M:%S"),flush=True)
print("ACCEPTED",a.root,flush=True)

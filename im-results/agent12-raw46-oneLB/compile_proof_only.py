"""Compile generated modules in dependency order; preserve successful chunks.
Set LEAN_PATH to the generated directory and accepted core. Use a fresh
directory after changing source; only resume a pinned, unchanged generation.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import json,subprocess,time,sys
p=Path(sys.argv[1]).resolve();graph=json.loads((p/"build.json").read_text())
jobs=int(sys.argv[2]) if len(sys.argv)>2 else 2
budget=int(sys.argv[3]) if len(sys.argv)>3 else 100;now=time.monotonic()
done={m for m in graph if (p/(m+".olean")).exists()};pending=set(graph)-done;running={}
def compile(m):
    t=time.monotonic();log=p/(m+".log")
    with log.open("w") as f:
        r=subprocess.run(["lean","-o",m+".olean",m+".lean"],cwd=p,stdout=f,stderr=subprocess.STDOUT)
    return m,r.returncode,time.monotonic()-t
with ThreadPoolExecutor(jobs) as ex:
    while pending or running:
        ready=[m for m in graph if m in pending and set(graph[m])<=done]
        while ready and len(running)<jobs and time.monotonic()-now<budget:
            m=ready.pop(0);pending.remove(m);running[ex.submit(compile,m)]=m
        if not running:break
        fs,_=wait(running,return_when=FIRST_COMPLETED)
        for f in fs:
            m,rc,d=f.result();del running[f];print(m,rc,round(d,1),flush=True)
            if rc:
                print((p/(m+".log")).read_text()[-6000:],flush=True);raise SystemExit(1)
            done.add(m)
    print("compiled",len(done),"/",len(graph),"remaining",len(pending),flush=True)
    if pending and time.monotonic()-now<budget:raise RuntimeError("dependency cycle or missing input")

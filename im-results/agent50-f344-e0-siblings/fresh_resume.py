#!/usr/bin/env python3
"""Run the established proof-producing pipeline only on newly discovered misses."""
import json, pathlib, subprocess, sys
here=pathlib.Path(__file__).resolve().parent
data,out,tools=map(lambda p:pathlib.Path(p).resolve(),sys.argv[1:4]);move=sys.argv[4]
def run(name,*extra,check=True):
    return subprocess.run([sys.executable,str(here/name),str(data),str(out),str(tools),move,*map(str,extra)],check=check)
def read(name):return json.loads((data/name).read_text())
cfg=data/(move+".json")
out.mkdir(parents=True,exist_ok=True)
assert not read(move+".json")["direct"],"fresh discovery must have no existing direct proofs"
p=run("resume.py",check=False)
if p.returncode==0:
    (out/"root.txt").write_text(read(move+".json")["prefix"]+"\n")
    (data/"remaining_fresh.json").write_text("{}\n")
    sys.exit(0)
assert (data/"remaining_pair.json").is_file() and read("remaining_pair.json")
run("far_resume.py")
remaining=read("remaining_far.json")
if remaining:
    run("modular_resume.py",out)
    remaining=read("remaining_modular.json")
if remaining:
    run("learn_resume.py",out)
    remaining=read("remaining_learn.json")
(data/"remaining_fresh.json").write_text(json.dumps(remaining,indent=2)+"\n")
print("FRESH_TOTAL",move,len(read(move+".json")["direct"]),"remaining",len(remaining),remaining,flush=True)

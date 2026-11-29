#!/usr/bin/env python3
"""Generate a proof DAG for one classified subtree, without running discovery again."""
import argparse, importlib.util, sys, subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument("emitter",type=Path)
ap.add_argument("source",type=Path)
ap.add_argument("work",type=Path)
ap.add_argument("table")
ap.add_argument("cut",type=int)
ap.add_argument("prefix")
ap.add_argument("namespace")
ap.add_argument("--budget",type=int,default=1500)
ap.add_argument("--compress",type=Path,help="compress.py for raw certificates, if .min files are absent")
a=ap.parse_args()
assert len(a.table)==36 and a.table.count("---")>0
spec=importlib.util.spec_from_file_location("selected_emitter",a.emitter)
emit=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=emit
spec.loader.exec_module(emit)
source,work,table=a.source,a.work,a.table
work.mkdir(parents=True,exist_ok=True)
def matches(t):
    return all(table[i:i+3]=="---" or table[i:i+3]==t[i:i+3] for i in range(0,36,3))
with (source/"tree.tsv").open() as f, (work/"tree.tsv").open("w") as out:
    found=False;count=0
    for line in f:
        t=line.split()[0]
        if t==table:found=True
        if found:
            if not matches(t):break
            out.write(line);count+=1
    assert found and count>0
print("subtree nodes",count,flush=True)
certs={}
for name,meta in [("base",9),("more",9),("hard",2)]:
    src=source/(name+".min")
    if not src.exists():src=source/(name+".cert")
    dest=work/(name+".selected")
    with src.open() as f,dest.open("w") as out:
        for line in f:
            if matches(line.split()[0]):out.write(line)
    if src.suffix==".cert":
        assert a.compress is not None,"supply --compress or the compressed .min banks"
        p=work/(name+".min")
        subprocess.run([sys.executable,str(a.compress),str(dest),str(p),str(meta)],check=True)
        dest=p
    for t,c in emit.read_cert(dest,meta):
        assert t not in certs;certs[t]=c
late={x[0]:tuple(map(int,x[1:])) for x in map(str.split,(source/"late.tsv").read_text().splitlines()) if matches(x[0])}
emit.ROOT=table;emit.CUT=a.cut;emit.FUEL=table.count("---")
emit.PREFIX=a.prefix;emit.NS=a.namespace
root=emit.load_tree(work/"tree.tsv",certs,late)
name=emit.generate(root,certs,work/"proof",a.budget)
# The generated default bridge names the seven-hole parent; use the separately
# proved exact subtree identity instead.
(work/"proof"/(a.prefix+"Root.lean")).unlink()
print("subroot",name,"certs",len(certs),flush=True)

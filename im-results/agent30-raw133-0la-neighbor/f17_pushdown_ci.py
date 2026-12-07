#!/usr/bin/env python3
"""Original-source audit of the two remaining F17 leaves; no old bank replay."""
from pathlib import Path
import subprocess
import sys
import re
import json

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
OUT=Path("/tmp/f17-pushdown-out")
GEN=Path("/tmp/f17-pushdown-generated")
OUT.mkdir(parents=True,exist_ok=True)
subprocess.run([sys.executable,str(HERE/"f17_pushdown.py"),str(GEN)],check=True,cwd=REPO)
names=["BB6.Agent30F17PushdownR0.never","BB6.Agent30F17PushdownR5.never",
       "BB6.Agent30F17Pushdown.cover0","BB6.Agent30F17Pushdown.cover5"]
cmd=[sys.executable,"tools/lean_compile_closure.py",str(HERE/"F17PushdownCover.lean"),
     "--source-root",str(GEN),"--workdir",str(OUT/"compiled"),
     "--manifest",str(OUT/"manifest.json"),"--jobs","2",
     "--provenance-input",str(HERE/"f17_pushdown.py"),
     "--provenance-input",str(GEN/"f17-pushdown-witness.json"),
     "--theorem",names[-1]]
with (OUT/"compile.log").open("w") as stream:
    p=subprocess.Popen(cmd,cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    for line in p.stdout:
        print(line,end="",flush=True);stream.write(line)
    if p.wait():
        raise SystemExit(p.returncode)
allowed={"propext","Classical.choice","Quot.sound"}
pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",(OUT/"compile.log").read_text())
for name in names:
    ax=[set(a.strip() for a in raw.split(",") if a.strip()) for n,raw in pairs if n==name]
    assert ax and all(a<=allowed for a in ax),(name,ax)
    print("LEAN AXIOMS",name,sorted(ax[0]),flush=True)
(OUT/"f17-pushdown-witness.json").write_bytes((GEN/"f17-pushdown-witness.json").read_bytes())
print("BOTH F17 RESIDUAL LEAF COVERS CHECKED",flush=True)

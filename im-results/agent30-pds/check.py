#!/usr/bin/env python3
from pathlib import Path
import json,subprocess,sys,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
spec=HERE/sys.argv[1]
OUT=Path("/tmp/agent30-pds-out")
GEN=Path("/tmp/agent30-pds-gen")
OUT.mkdir(parents=True,exist_ok=True)
subprocess.run([sys.executable,str(HERE/"build.py"),str(spec),str(GEN)],check=True,cwd=ROOT)
cases=json.loads(spec.read_text())
names=[n for c in cases for n in ("BB6.Agent30PDS"+c["name"]+".never","BB6.Agent30PDSBatch.cover"+c["name"])]
cmd=[sys.executable,"tools/lean_compile_closure.py",str(GEN/"Agent30PDSBatch.lean"),
     "--source-root",str(GEN),"--workdir",str(OUT/"compiled"),"--manifest",str(OUT/"manifest.json"),
     "--jobs","2","--provenance-input",str(spec),"--provenance-input",str(HERE/"build.py"),
     "--provenance-input",str(HERE.parent/"agent30-raw133-0la-neighbor"/"f17_pushdown.py"),
     "--provenance-input",str(GEN/"witnesses.json"),"--theorem",names[-1]]
with (OUT/"compile.log").open("w") as stream:
    p=subprocess.Popen(cmd,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    for line in p.stdout:
        print(line,end="",flush=True);stream.write(line)
    if p.wait():raise SystemExit(p.returncode)
allowed={"propext","Classical.choice","Quot.sound"}
pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",(OUT/"compile.log").read_text())
for name in names:
    ax=[set(a.strip() for a in raw.split(",") if a.strip()) for n,raw in pairs if n==name]
    assert ax and all(a<=allowed for a in ax),(name,ax)
    print("LEAN AXIOMS",name,sorted(ax[0]),flush=True)
(OUT/"witnesses.json").write_bytes((GEN/"witnesses.json").read_bytes())
print("ALL EXACT PDS LEAF COVERS CHECKED",flush=True)

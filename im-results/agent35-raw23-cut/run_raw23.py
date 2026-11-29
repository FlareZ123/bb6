#!/usr/bin/env python3
"""Use the shared exact cut engine and stop at two already-certified two-hole parents.
The source proof is not assumed by the discovery stage: tag 5 is changed into an explicit residual.
"""
from pathlib import Path
import sys,json,subprocess
H=Path(__file__).resolve().parent
A=H.parent/"agent1-multiparent-cut"
cfg=json.loads((A/"parents.json").read_text())["raw23"]
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
targets=["1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_------",
         "1RB1RA_1RC---_0LD0RA_1RF1LE_---1LF_1LC0LF"]
(out/"targets.txt").write_text("\n".join(targets)+"\n")
(out/"cycles.txt").write_text("")
binary=out/"discover"
subprocess.run(["g++","-std=c++17","-O3","-I",str(H.parent/"agent32-linear-side-cycle"),str(A/"discover.cpp"),"-o",str(binary)],check=True)
p=out/"root"
subprocess.run([str(binary),cfg["table"],str(cfg["cut"]),str(cfg["limit"]),str(cfg["depth"]),str(out/"targets.txt"),str(out/"cycles.txt"),str(p)],check=True)
# Keep both known parent obligations visible for the kernel-checked conditional consumer.
raw=Path(str(p)+".tsv").read_text().splitlines()
target_rows=[]
rows=[]
for line in raw:
    fields=line.split()
    if fields[2]=="5":
        target_rows.append(fields[0])
        fields[2]="0"
        fields[3:]=["0"]*6
    rows.append(" ".join(fields))
assert sorted(target_rows)==sorted(t.replace("_","") for t in targets),target_rows
tsv=out/"root-with-known-parents.tsv"
tsv.write_text("\n".join(rows)+"\n")
subprocess.run([sys.executable,str(A/"emit.py"),"raw23",str(tsv),str(out/"generated")],check=True)
print("Two exact known-parent endpoints retained:",target_rows)

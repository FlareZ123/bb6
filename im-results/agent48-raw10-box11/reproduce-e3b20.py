#!/usr/bin/env python3
"""Reproduce E0=3 B1=20 in the Box12 common dependency directory.

Copy this directory's compressed inputs, Box11Core.lean,
Box11BranchCore.lean, Box11Join.lean, upgrade-branch-joins.py and scan.py into the recovered work directory.
Box6 artifact 15158192432 supplies the exact semantic dependencies and
ngram generator; Box12 common artifact 15250836225 supplies PackedFinite.
The archive hashes are in ../agent48-raw10-box12/recover-join.py.
Use Lean 4.36.0-rc2, LEAN_PATH including the work and extracted Box6 objects.
Run this script with --box6 pointing to the directory containing the
Box6 archive's home/ and tmp/ entries (usually work/deps).
The search replays only the cheap deterministic first-hole and ngram
phase; all expensive Block-FAR search choices are fixed.
"""
import argparse,base64,hashlib,json,os,subprocess,sys,zlib
from pathlib import Path

def unpack(name,expected=None):
    raw=zlib.decompress(base64.b64decode(Path(name).read_text()))
    if expected: assert hashlib.sha256(raw).hexdigest()==expected,(name,hashlib.sha256(raw).hexdigest())
    return json.loads(raw)
def write(name,content):
    Path(name).write_text(content)
def run(*args):
    subprocess.run(args,check=True)

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--box6",type=Path,required=True)
p.add_argument("--emit-only",action="store_true")
a=p.parse_args()
deps=a.box6.resolve()
generated=deps/"home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated"
assert (generated/"ngram.py").is_file()
os.environ["LEAN_PATH"]=os.pathsep.join([str(Path.cwd()),str(deps/"tmp/a49-raw10-box6-probe"),os.environ.get("LEAN_PATH","")])
old=unpack("e3-more-source.json.zlib.b64","a2661efe6b503980620dd6fb52e4faab8a16b608972e06da765d980cb1175838")
write("blocksearch2.py",old["blocksearch2.py"])
wide=unpack("e3-width4-source.json.zlib.b64")
write("extend_width4.py",wide["extend_width4.py"])
em=wide["emit_width_general.py"].replace("if k==2 and D<30:","if k<=2 and D<10:").replace("k in (2,3,4)","k in (1,2,3,4)").replace("limit=12000","limit=30000")
write("emit_width_general.py",em)
for name,s in unpack("e3-branch-replay.json.zlib.b64","14ebf451206708accd0b920035039b6f36cf2fdee819b5b349c4b0e5484f8f00").items():
    assert name in {"OneRASparseBlock1.lean","emit_branch.py","solve_new.py","compile_branch.py"}
    write(name,s.replace("../home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated",str(generated)))
for name,s in unpack("e3-b20-recipes.json.zlib.b64","15005b2edbb9be0d1f9ef960962ba284c4db3566568fce0c99c0c6bd22d8e564").items():
    assert name in {"e3b20-recipes.json","e3b20-hardmore.json"}
    write(name,s)
for k in (2,3):
    for name in (f"OneRASparseBlock{k}",f"OneRASparse{k}"):
        if not Path(name+".lean").exists():
            candidates=list(deps.rglob(name+".lean"))
            assert len(candidates)==1,(name,candidates)
            write(name+".lean",candidates[0].read_text())
s=Path("OneRASparse2.lean").read_text().replace("OneRASparseBlock2","OneRASparseBlock1").replace("Agent48Sparse2","Agent48Sparse1").replace("24*l.val+4*q.val","12*l.val+2*q.val").replace("x/4","x/2").replace("x%4","x%2")
write("OneRASparse1.lean",s)
run(sys.executable,"extend_width4.py")
run(sys.executable,"scan.py","3","200","20")
run(sys.executable,"solve_new.py","20")
from emit_width_general import emit
for i,(t,params) in enumerate(json.loads(Path("e3b20-recipes.json").read_text())):
    name=f"E3B20X{i}"
    write(name+".lean",emit(t,params,name))
run(sys.executable,"upgrade-branch-joins.py")
run(sys.executable,"emit_branch.py","20")
if not a.emit_only:
    for name in ("Box11Core","Box11BranchCore","Box11Join",*(x for k in (1,2,3,4) for x in (f"OneRASparseBlock{k}",f"OneRASparse{k}"))):
        run("lean","-j1","-o",name+".olean",name+".lean")
    run(sys.executable,"compile_branch.py","20")

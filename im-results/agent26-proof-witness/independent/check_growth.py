#!/usr/bin/env python3
"""Build the independently checked zipper proof without repository imports.

Run from any directory with Lean 4.36.0-rc2 (or set LEAN executable).
The generated files are isolated from the live module namespace.
No mock imports, axioms, sorry or native_decide.
"""
import os
import pathlib
import re
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = os.environ.get("LEAN", "lean")
sources = ["PumpWord.lean", "F412F1FiveUnary.lean", "F412F1Alternating.lean", "F412F1Auto.lean", "F412F1AutoExtra.lean", "F412F1Side.lean", "F412F1Binary.lean", "F412F1BinaryPair.lean", "F412F1AutoLong.lean", "F412F1Counter9.lean"]
def translated(s):
    s = s.replace("import F412Partition\nimport SweepPumping","import F412IndependentCore")
    s = s.replace("import SweepPumping","import F412IndependentCore")
    s = s.replace("import F412Partition\nimport PumpWord","import IndependentPumpWord")
    s = s.replace("namespace BB6.Agent26PumpWord","namespace BB6.Agent26IndependentPumpWord")
    s = s.replace("end BB6.Agent26PumpWord","end BB6.Agent26IndependentPumpWord")
    s = s.replace("open BB6Coverage.Agent31Pump","open BB6.Agent26Independent")
    s = s.replace("open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord","open BB6.Agent26Independent BB6.Agent26IndependentPumpWord")
    s = s.replace("open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump","open BB6.Agent26Independent")
    s = s.replace("BB6.Agent26F412F1","BB6.Agent26IndependentF412F1")
    # WeightedBound is a separate repository convention; NeverHalts is the
    # direct universal statement for this standalone semantics.
    s = re.sub(r"theorem bound \(v : V\).*?weighted_never B m \(never v m hm\)\n","",s,flags=re.S)
    return s.replace("#print axioms bound\n","")
with tempfile.TemporaryDirectory(prefix="f412-independent-") as tmp:
    work = pathlib.Path(tmp)
    shutil.copy2(HERE/"F412IndependentCore.lean",work/"F412IndependentCore.lean")
    for name in sources:
        (work/("Independent"+name)).write_text(translated((ROOT/name).read_text(encoding="utf8")),encoding="utf8")
    env = dict(os.environ, LEAN_PATH=str(work))
    proofs = []
    for name in ["F412IndependentCore.lean"]+["Independent"+n for n in sources]:
        s = subprocess.run([LEAN,"-o",name.removesuffix(".lean")+".olean",name],cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout
        print(s,end="")
        for theorem, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
            assert set(x.strip() for x in ax.split(",") if x.strip()) <= {"propext","Quot.sound","Classical.choice"}, (theorem,ax)
            if theorem.endswith(".never"): proofs.append(theorem)
    assert len(set(proofs))==36, proofs
    print("PASS: 36 declarations; three parametric declarations cover 5+4+4 variants, plus 33 individual leaves = 46 partial tables.")

#!/usr/bin/env python3
"""Resume only the missing X22 S19 group, partitioning its independent subcuts."""
import re,sys,json
from pathlib import Path
import f15_recovery_ci as f
import grouped_ci as g
HERE=Path(__file__).resolve().parent
PINS=HERE/"f15-resume-pins.json"
f.pins.update(json.loads(PINS.read_text()))
original=f.source
def source():
    plan=original()
    p=f.SRC/"22"/"Raw133A10F15X22Kid22S19.lean"
    txt=p.read_text()
    start=txt.index("def kid22S19S00 : Cut")
    end=txt.index("def kid22S19Kids :")
    head=txt[:start];tail=txt[end:]
    parts=re.split(r"(?=^def kid22S19S\d\d : Cut :=)",txt[start:end],flags=re.M)
    parts=[s for s in parts if s.strip()]
    assert len(parts)==24
    ns="BB6.Agent10Raw133F15X22"
    imports=[]
    for i in range(6):
        name=p.stem+"Part"+str(i)
        imports.append("import "+name)
        block="".join(parts[i*4:(i+1)*4])
        names=re.findall(r"^theorem (checked_kid22S19S\d\d) :",block,re.M)
        assert len(names)==4
        (p.parent/(name+".lean")).write_text(head+block+"\n"+"\n".join("#print axioms "+n for n in names)+"\nend "+ns+"\n")
    p.write_text("\n".join(imports)+"\n"+head[head.index("namespace "):]+tail)
    return plan
f.source=source
def missing(group):
    source();inputs=f.TMP/"inputs";f.fetch("f15-prep-22",inputs/"prep")
    directory=f.SRC/"22"
    if group=="6":
        roots=[directory/("Raw133A10F15X22Kid22S"+s+".lean") for s in ("02","07","12","23")]
    else: roots=[directory/("Raw133A10F15X22Kid22S19Part"+group+".lean")]
    names=["BB6.Agent10Raw133F15X22."+m for p in roots for m in re.findall(r"^#print axioms (\w+)$",p.read_text(),re.M)]
    f.compile(roots,inputs,[directory],names,jobs=2)
def child(move):
    stage=Path("/tmp/f15-stage")
    for group in range(4):
        if move=="22" and group==2:continue
        key=f"f15-kids-{move}-{group}"
        f.fetch(key,stage/key)
    # S19 is now divided into separate exact proof roots, other accepted roots unchanged.
    plan=source();root=f.SRC/move/(plan["branches"][move]["root"]+".lean")
    data=f.compile([root],stage,[f.SRC/move],[plan["branches"][move]["theorem"]],jobs=2)
    if move=="22":
        expected={"Raw133A10F15X22Kid22S19Part"+str(i) for i in range(6)}
        assert expected<=set(data["precompiled_core"]["reused_modules"])
    print("RESUMED EXACT CHILD",move)
if __name__=="__main__":
    if sys.argv[1]=="parent": f.parent()
    else:globals()[sys.argv[1]](*sys.argv[2:])

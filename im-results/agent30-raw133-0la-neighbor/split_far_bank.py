#!/usr/bin/env python3
"""Split a generated FAR bank into an exact data module, twelve independent
row-check modules, and its original public theorem module.
The source table, certificate, choices, and safe theorem statements
remain unchanged. The new proof uses FARReuseRows, not a trusted evaluator."""
import re
import sys
from pathlib import Path

def split(path):
    path=Path(path)
    text=path.read_text()
    if "import FARReuseRows" in text:
        return
    head, body=text.split("def sharedCert",1)
    body="def sharedCert"+body
    ns=re.search(r"^namespace (.+)$",head,re.M)[1]
    end="end "+ns+"\n"
    assert body.endswith(end)
    name=path.stem
    data=[]
    rows=[[] for _ in range(12)]
    bank=body
    for m in re.finditer(r"^(def sharedCert(\d+) : .*\n)(def sharedChoices\2 : .*\n)(theorem sharedChecked\2 : .* := by decide \+kernel\n)",body,re.M):
        cert, gid, choices, proof=m.groups()
        data.extend([cert,choices])
        for i in range(12):
            q,a=i//2,["false","true"][i%2]
            if i==0:
                rows[i].append(f"theorem seed{gid} : BB6.Agent10FARReuse.seedOK sharedCert{gid} = true := by decide +kernel\n")
            rows[i].append(f"theorem row{gid}_{i:02} : BB6.Agent10FARReuse.choicesRow sharedCert{gid} sharedChoices{gid} {q} {a} = true := by decide +kernel\n#print axioms row{gid}_{i:02}\n")
        replace=proof.replace("by decide +kernel\n",f"by\n  apply BB6.Agent10FARReuse.choicesOK_of_rows\n  · exact seed{gid}\n  · intro q a\n    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n    all_goals cases a\n"+"".join(f"    · exact row{gid}_{i:02}\n" for i in range(12)))
        bank=bank.replace(cert+choices+proof,replace)
    assert data and "def sharedCert" not in bank
    data_name=name+"Data"
    (path.parent/(data_name+".lean")).write_text("import FARReuseRows\n"+head+"".join(data)+end)
    for i,rs in enumerate(rows):
        (path.parent/(name+f"Row{i:02}.lean")).write_text(f"import {data_name}\n"+head+"".join(rs)+end)
    path.write_text("".join(f"import {name}Row{i:02}\n" for i in range(12))+head+bank)
    print("SPLIT",path,"groups",len(data)//2,flush=True)

if __name__=="__main__":
    split(sys.argv[1])

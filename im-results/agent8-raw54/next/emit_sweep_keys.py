#!/usr/bin/env python3
"""Emit exact symbolic-sweep bank modules with CoveredKeys exports."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'symbolic-bank'))
from emit_bank import record

def emit(rows,out,chunk,stem):
    out.mkdir(exist_ok=True,parents=True)
    for i in range(0,len(rows),chunk):
        name=f'{stem}{i//chunk:04d}'; ns=f'BB6.Agent8Raw54.{name}'; a=rows[i:i+chunk]; ids=[x['id'] for x in a]
        s=f'import Raw54SymbolicBank\nimport Raw54OneRDGraft\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6Coverage.SymbolicSweep.Bank\n'
        for r in a:
            j=r['id']; s+=f'-- {r["table"]}\ndef r{j} : Record := {record(r)}\ntheorem check{j} : r{j}.check = true := by decide +kernel\ntheorem cover{j} (B : Nat) : Cover (WeightedBound B) (decode r{j}.codes) := r{j}.cover check{j} B\n'
        s+='def keys : List (List (Option Transition)) := ['+','.join(f'key (decode r{j}.codes)' for j in ids)+']\ntheorem covered (B : Nat) : CoveredKeys B keys :=\n  '+''.join(f'consCovered (cover{j} B) (' for j in ids)+'emptyCovered B'+')'*len(ids)+f'\n#print axioms covered\nend {ns}\n'
        (out/(name+'.lean')).write_text(s)
if __name__=='__main__':
    rows=[r for x in Path(sys.argv[1]).read_text().splitlines() if 'phases' in (r:=json.loads(x))]
    rows.sort(key=lambda r:r['id'])
    emit(rows,Path(sys.argv[2]),int(sys.argv[3]),sys.argv[4])

"""Emit deterministic kernel-checked shards from untrusted symbolic-search JSONL."""
import json, sys
from pathlib import Path

def boollit(b): return 'true' if b else 'false'
def blit(bits): return '['+','.join(boollit(x=='1') for x in bits)+']'
def wlit(w):
    return '['+','.join('.bit '+boollit(a=='1') if a in ('0','1') else '.repeated '+blit(a[1:]) if a.startswith('*') else '.tail'+a for a in w)+']'
def zlit(z):return f'⟨{z[0]},{wlit(z[1])},{wlit(z[2])}⟩'
def phase(f):
    if f[0]=='bridge':return f'.bridge {f[1]}'
    if f[0]=='sweep':
        _,d,q,lp,rp,I,O,ls,rs,n=f
        return f'.sweep ⟨{boollit(d)},{q},{blit(lp)},{blit(rp)},{blit(I)},{blit(O)},{wlit(ls)},{wlit(rs)},{n}⟩'
    _,d,rev,q,pre,suf,P,b,other=f
    return f'.cut ⟨{boollit(d)},{boollit(rev)},{q},{wlit(pre)},{wlit(suf)},{blit(P)},{boollit(b=="1")},{wlit(other)}⟩'
def codes(table):
    table=table.replace('_','');assert len(table)==36
    return [24 if t=='---' else int(t[0])*12+(t[1]=='R')*6+ord(t[2])-65 for t in [table[i:i+3] for i in range(0,36,3)]]
def record(x):
    return f'⟨{codes(x["table"])}, ⟨{x["entry"]}, {zlit(x["initial"])}, [\n  '+',\n  '.join(phase(f) for f in x['phases'])+'\n]⟩⟩'

def emit(rows,out,chunk=6,stem='Raw54SymbolicBankPart'):
    out.mkdir(exist_ok=True,parents=True); names=[]
    for i in range(0,len(rows),chunk):
        part=rows[i:i+chunk];name=f'{stem}{i//chunk:02d}';names.append(name)
        s='import Raw54SymbolicBank\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
        s+=f'namespace BB6Coverage.SymbolicSweep.Bank.{name}\nopen BB6Coverage BB6.Agent13BlankDelay\n'
        for r in part:
            id=r['id'];s+=f'\n-- Original roster index {id}: {r["table"]}\ndef r{id} : Record := '+record(r)+'\n'
            s+=f'theorem check{id} : r{id}.check = true := by decide +kernel\n'
            s+=f'theorem never{id} : ∀ m, compatible (decode r{id}.codes) m → NeverHalts m := r{id}.never check{id}\n'
        ids=[r['id'] for r in part]
        s+='\ndef records : List Record := ['+','.join('r'+str(id) for id in ids)+']\n'
        s+='theorem checked : records.all Record.check = true := by\n  simp [records,'+','.join('check'+str(id) for id in ids)+']\n'
        s+='theorem covers (B : Nat) : ∀ r ∈ records, Cover (WeightedBound B) (decode r.codes) := bank_cover records checked B\n'
        s+=f'#print axioms covers\nend BB6Coverage.SymbolicSweep.Bank.{name}\n'
        (out/(name+'.lean')).write_text(s)
    s=''.join('import '+name+'\n' for name in names)+'''set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.SymbolicSweep.Bank.All
open BB6Coverage BB6.Agent13BlankDelay
'''
    s+='def records : List Record := '+' ++ '.join(name+'.records' for name in names)+'\n'
    s+='theorem checked : records.all Record.check = true := by\n  simp [records,List.all_append,'+','.join(name+'.checked' for name in names)+']\n'
    s+='theorem count : records.length = '+str(len(rows))+' := by decide +kernel\n'
    s+='theorem covers (B : Nat) : ∀ r ∈ records, Cover (WeightedBound B) (decode r.codes) := bank_cover records checked B\n'
    s+='#print axioms count\n#print axioms covers\nend BB6Coverage.SymbolicSweep.Bank.All\n'
    (out/(stem+'All.lean')).write_text(s)
    return names
if __name__=='__main__':
    rows=[r for line in Path(sys.argv[1]).read_text().splitlines() if 'phases' in (r:=json.loads(line))]
    rows.sort(key=lambda r:r['id']); assert len({r['id'] for r in rows})==len(rows)
    emit(rows,Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 6)

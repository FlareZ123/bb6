"""Generate the exact blank-to-F(28,3,10,3) entry proofs in bounded chunks.

Run after generate_variable_sweep_lean.py; the target source imports the
corresponding generated table. Generated Lean proofs require kernel checking.
"""
import sys
from pathlib import Path
import discover_variable_sweeps as m

ENTRY={594:42703,601:48349,647:46231}
F='111111'+m.P*28+m.A+m.Q*3+m.P*10+m.D+m.P*3+'111'

def conf(z):
    q,l,r=z
    return f'⟨{q},b "{l}",b "{r}"⟩'

def gen(i):
    p=m.parse(m.M[i]);c=(0,'','');steps=ENTRY[i]
    S=f'''import Raw44Multi{i}
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent16.Raw44Multi{i}
open BB6Coverage Agent31Pump

'''
    chunks=[]
    for start in range(0,steps,100):
        a=c;k=min(100,steps-start)
        for _ in range(k):
            c,err=m.step(p,c)
            assert err is None, (i,start,err)
        name=f'entry{start}'
        S+=f'theorem {name} : run0 table {k} {conf(a)} = some {conf(c)} := by rfl\n'
        chunks.append((name,k))
    assert c==(1,'',F)
    S+=f'\ntheorem entry : run0 table {steps} ⟨0,[],[]⟩ = some {conf(c)} := by\n'
    # Compose in constant-size blocks to avoid a huge nested expression.
    for j in range(0,len(chunks),20):
        g=chunks[j:j+20];expr=g[-1][0]
        for name,k in reversed(g[:-1]):expr=f'join0 {name} ({expr})'
        S+=f'  have h{j} := {expr}\n'
    expr=f'h{(len(chunks)-1)//20*20}'
    for j in reversed(range(0,(len(chunks)-1)//20*20,20)):expr=f'join0 h{j} ({expr})'
    S+=f'  exact {expr}\n\n#print axioms entry\nend BB6Coverage.Agent16.Raw44Multi{i}\n'
    Path(f'Raw44Multi{i}Entry.lean').write_text(S)

if __name__=='__main__':
    for i in map(int,sys.argv[1:] or ENTRY):gen(i)

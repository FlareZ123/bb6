"""Generate direct Lean replay of the three independent-counter transfers.

First run discover_variable_sweeps.py. Then run this file with the desired
machine IDs from the directory containing the multipump JSON files.
Requires Agent16VariableSweep and Agent46AutoPump on LEAN_PATH.
Candidate output: the generated Path lemmas must pass lean before use.
"""
import sys,json,itertools
from pathlib import Path
import discover_variable_sweeps as m

def bits(s):return 'b '+json.dumps(s)
def tape(w):
    if len(w)==1:return '('+bits(w[0])+')'
    pre,(v,B),*R=w
    return f'({bits(pre)} ++ (rep ({bits(B)}) (e {v}) ++ {tape(R)}))'
def conf(z):return f'⟨{z[0]},{tape(z[1])},{tape(z[2])}⟩'
def word(w):
    if len(w)==1:return f'(.lit ({bits(w[0])}))'
    pre,(v,B),*R=w
    return f'(.periodic ({bits(pre)}) ({bits(B)}) {v} {word(R)})'
def unpack(z):
    return (z[0],tuple(tuple(s) if isinstance(s,list) else s for s in z[1]),
            tuple(tuple(s) if isinstance(s,list) else s for s in z[2]))

def replay(z,op):
    q,l,r=z
    if op[0]=='steps':
        for _ in range(op[1]):
            z=m.primitive(z);assert z is not None
        return z,str(op[1]),'rfl'
    side,n,k,v=op
    if side=='right':
        rp,(v2,I),*R=r;lp=l[0][:n];L=(l[0][n:],*l[1:])
        assert v==v2
        res=m.local(q,lp,rp,I,'R');assert res and res[0]==k;O=res[1]
        out=q,(lp,(v,O),*L),m.push(tuple(R),rp)
    else:
        lp,(v2,I),*L=l;rp=r[0][:n];R=(r[0][n:],*r[1:])
        assert v==v2
        res=m.local(q,lp,rp,I,'L');assert res and res[0]==k;O=res[1]
        out=q,m.push(tuple(L),lp),(rp,(v,O),*R)
    proof=f'simpa [b,List.append_assoc] using sweep{side[0].upper()} table {q} ({bits(lp)}) ({bits(rp)}) ({bits(I)}) ({bits(O)}) {k} (by intro L R; rfl) (e {v}) {tape(L)} {tape(R)}'
    return out,f'({k}*(e {v}))',proof

def gen(i):
    m.p=m.parse(m.M[i]);m.local.cache_clear()
    t=m.M[i].replace('_','');cases=[]
    for j in range(12):
        v=t[j*3:j*3+3]
        if v!='---':
            cases.append(f'  | {j//2},{str(bool(j%2)).lower()} => some (some ⟨{str(v[0]=="1").lower()},{str(v[1]=="R").lower()},{ord(v[2])-65}⟩)')
    S=f'''import Agent16VariableSweep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi{i}
open BB6Coverage Agent31Pump Auto Multi

def b (s : String) : List Bool := s.toList.map (· == '1')
def table : PartialMachine := fun s => match s.1.val,s.2 with
{chr(10).join(cases)}
  | _,_ => none
'''
    for typ in ['dec','zero','reset']:
        x=json.loads(Path(f'multipump{i}-{typ}.json').read_text())
        z=unpack(x[2]);goal=unpack(x[3]);start=z;ops=[]
        for k,g in itertools.groupby(x[-1],key=lambda a:a[0]=='step'):
            a=list(g)
            if k:
                n=len(a)
                while n:
                    nn=min(n,100);ops.append(['steps',nn]);n-=nn
            else:ops.extend(a)
        names=[];costs=[]
        for j,op in enumerate(ops):
            out,cost,proof=replay(z,op);name=f'{typ}{j}'
            names.append(name);costs.append(cost)
            S+=f'\ntheorem {name} (e : Nat → Nat) : run0 table {cost} {conf(z)} = some {conf(out)} := by\n  {proof}\n'
            z=out
        S+=f'\ndef {typ}Start (e : Nat → Nat) : Z0 := {conf(start)}\ndef {typ}Goal (e : Nat → Nat) : Z0 := {conf(goal)}\n'
        assert z[0]==goal[0]==1 and z[1]==goal[1]==('',)
        right=costs[-1]
        for c in reversed(costs[:-1]):right=f'({c}+{right})'
        S+=f'\ntheorem {typ}Path (e : Nat → Nat) : ∃ k, 0 < k ∧ run0 table k ({typ}Start e) = some ({typ}Goal e) := by\n'
        S+=f'  have h := '+''.join(f'join0 ({name} e) (' for name in names[:-1])+f'{names[-1]} e'+')'*(len(names)-1)+'\n'
        S+=f'  have hn := same {word(z[2])} {word(goal[2])} (by decide +kernel) e\n  simp only [W.eval,List.append_assoc] at hn\n'
        S+=f'  refine ⟨{right}, by omega, ?_⟩\n  unfold {typ}Start {typ}Goal\n  rw [← hn]\n  exact h\n'
    S+=f'\nend BB6Coverage.Agent16.Raw44Multi{i}\n'
    Path(f'Raw44Multi{i}.lean').write_text(S)
    print(i,len(S),flush=True)

if __name__=='__main__':
    for i in map(int,sys.argv[1:] or m.M):gen(i)

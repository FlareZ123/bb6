"""Untrusted trace generation; Lean checks each finite chunk independently.
Usage: python3 emit_raw17_drift.py PATH_TO_GENERATED_DIRECTORY
"""
from itertools import groupby
from pathlib import Path
import sys
TABLE='1RB---1RC0LC1LB0RD1RD1RE1LF1RA0LB0LF'
TR=[None if s=='---' else (int(s[0]),s[1]=='R',ord(s[2])-65) for s in [TABLE[i:i+3] for i in range(0,36,3)]]

def trace(z,n,guard=False):
    q,l,r=z
    for _ in range(n):
        a=l[0] if l else 0
        tr=TR[2*q+a]
        assert tr is not None
        w,d,q=tr
        if d:
            if guard and not r: raise ValueError('frame touched')
            l=(r[:1] or [0])+[w]+l[1:];r=r[1:]
        else:r=[w]+r;l=l[1:]
    return q,l,r

def word(xs):
    if not xs:return '[]'
    return '('+' ++ '.join(f'List.replicate {len(list(g))} {str(bool(b)).lower()}' for b,g in groupby(xs))+')'
def cfg(z):
    q,l,r=z
    return f'⟨{q},{word(l)},{word(r)}⟩'

HEADER=['set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace BB6.Agent9Raw17Drift','open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9GuardedRightFrame']
def write(path, imports, lines):
    path.write_text('\n'.join(['import '+m for m in imports]+HEADER+lines+['end BB6.Agent9Raw17Drift','']))
def emit(path):
    path.mkdir(parents=True,exist_ok=True)
    data=['def table : PartialMachine := fun s =>','  match s.1.val,s.2 with']
    for i,t in enumerate(TR):
        if t is not None:
            w,d,q=t;data.append(f'  | {i//2},{str(bool(i%2)).lower()} => some (some ⟨{str(bool(w)).lower()},{str(d).lower()},{q}⟩)')
    data+=['  | _,_ => none','']
    l=[1]*9+[0,1]
    start=(4,l,[0]*161);finish=(4,l,[0]*361+[1])
    assert trace(start,67305,True)==finish
    assert trace((0,[],[]),67356)==finish
    imports=[];root=[]
    for name,n,start,guard in [('boot',67356,(0,[],[]),False),('epoch',67305,start,True)]:
        z=start;data.append(f'def {name}Cfg000 : Z0 := {cfg(z)}')
        t=0;i=0;lines=[]
        while t<n:
            k=min(512,n-t);w=trace(z,k,guard);j=i+1
            data.append(f'def {name}Cfg{j:03} : Z0 := {cfg(w)}')
            run='guardedRun' if guard else 'run0'
            lines.append(f'theorem {name}Step{i:03} : {run} table {k} {name}Cfg{i:03} = some {name}Cfg{j:03} := by decide')
            if guard:
                rhs=f'guardedRun_frame table {k} {name}Cfg{i:03} {name}Cfg{j:03} R {name}Step{i:03}'
                if i:rhs=f'join0 ({name}Run{i:03} R) ({rhs})'
                root.append(f'theorem {name}Run{j:03} (R : List Bool) : run0 table {t+k} (extend {name}Cfg000 R) = some (extend {name}Cfg{j:03} R) := {rhs}')
            else:
                rhs=f'{name}Step{i:03}' if not i else f'join0 {name}Run{i:03} {name}Step{i:03}'
                root.append(f'theorem {name}Run{j:03} : run0 table {t+k} {name}Cfg000 = some {name}Cfg{j:03} := {rhs}')
            t+=k;i=j;z=w
            if i%8==0 or t==n:
                mod=f'Raw17Drift{name.title()}Chunk{i:03}'
                write(path/(mod+'.lean'),['Raw17DriftTable'],lines)
                imports.append(mod);lines=[]
        if guard:
            root.append(f'theorem epochFrame (R : List Bool) : run0 table {n} (extend {name}Cfg000 R) = some (extend {name}Cfg{i:03} R) := {name}Run{i:03} R')
            root.append(f'theorem epochExact (R : List Bool) : run0 table {n} ⟨4,{word(l)},List.replicate 161 false ++ R⟩ = some ⟨4,{word(l)},List.replicate 361 false ++ [true] ++ R⟩ := epochFrame R')
        else:
            root.append(f'theorem bootExact : run0 table {n} ⟨0,[],[]⟩ = some ⟨4,{word(l)},List.replicate 361 false ++ [true]⟩ := {name}Run{i:03}')
    write(path/'Raw17DriftTable.lean',['GuardedRightFrame'],data)
    root += ['def left : List Bool := List.replicate 9 true ++ [false,true]',
             'def block : List Bool := List.replicate 200 false ++ [true]',
             'def family (k : Nat) : Z0 := ⟨4,left,List.replicate 161 false ++ rep block (k+1)⟩',
             'theorem first : run0 table 67356 ⟨0,[],[]⟩ = some (family 0) := bootExact',
             'theorem growth (k : Nat) : run0 table 67305 (family k) = some (family (k+1)) := by',
             '  have h := epochExact (rep block (k+1))',
             '  rw [show List.replicate 361 false = List.replicate 161 false ++ List.replicate 200 false from rfl] at h',
             '  simpa only [family,rep,block,List.append_assoc] using h',
             'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=',
             '  never_of_growth table family 67356 (fun _ => 67305) first (by intro k; decide) growth m hm',
             '#print axioms never','#print axioms growth','#print axioms epochExact','#print axioms bootExact']
    write(path/'Raw17DriftProof.lean',imports,root)
    (path/'Raw17D0RdDriftConsumer.lean').write_text('''import Raw17DriftProof
import WeightedTNF
namespace BB6Generated.Raw17D0RdDrift
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17Drift.table
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9Raw17Drift.never m hm)
#print axioms safe
end BB6Generated.Raw17D0RdDrift
''')
if __name__=='__main__':emit(Path(sys.argv[1]))

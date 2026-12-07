#!/usr/bin/env python3
"""Generate chunked exact zipper prefix proofs for F15 X22 S19 S10.
Usage: python f15_long_prefix.py /tmp/grouped-src/22/Raw133A10F15X22Kid22S19Part2.lean
The Python snapshots are untrusted: each segment is checked by Lean's kernel.
Run before compiling Part2; no other generated source is changed.
"""
import sys
from pathlib import Path
p=Path(sys.argv[1])
s=p.read_text()
assert 'def kid22S19S10 : Cut' in s
base=[(1,1,1),(0,0,5),(1,1,2),None,(0,1,3),(1,1,4),(1,0,4),(0,1,4),(0,0,0),(1,1,1),None,(1,0,3)]
def bits(xs): return '['+','.join('true' if x else 'false' for x in xs)+']'
def z(q,h,l,r): return f'⟨{q},({h}),{bits(l)},{bits(r)}⟩'
def generate(i,e,k):
    tab=base.copy();tab[3]=(i//12,(i//6)%2,i%6)
    name='long'+str(i)
    w,rr,n=tab[3]
    lines=[f'def {name}Table : PartialMachine := refine (refine (refine (child ⟨true,true,4⟩) (4,true) (some ⟨true,true,1⟩)) (3,true) (some ⟨false,true,4⟩)) (1,true) (some ⟨{str(bool(w)).lower()},{str(bool(rr)).lower()},{n}⟩)']
    q,h,l,r=0,0,[],[]
    last=0
    lines += [f'def {name}Z0 : Z := start',f'theorem {name}P0 : zrun {name}Table 0 start = some {name}Z0 := rfl']
    for j in range(1,e+1):
        w,rr,q=tab[2*q+(l[0] if l else 0)]
        if rr: h+=1;l=[r[0] if r else 0,w]+l[1:];r=r[1:]
        else: h-=1;l=l[1:];r=[w]+r
        if j%512==0 or j==e:
            lines += [f'def {name}Z{j} : Z := {z(q,h,l,r)}',
              f'theorem {name}C{j} : zrun {name}Table {j-last} {name}Z{last} = some {name}Z{j} := by decide +kernel',
              f'theorem {name}P{j} : zrun {name}Table {j} start = some {name}Z{j} := by exact join {name}P{last} {name}C{j}']
            last=j
    assert q==3 and h==242
    lines += [f'theorem {name}Safe (m : Machine) (hm : compatible {name}Table m) : WeightedBound 1000000 m := by',
      f'  apply weighted_never 1000000 m',
      f'  apply zipCycle_sound {name}Table {e} {k} true 242 (by decide) _ m hm',
      f'  unfold zipCycle',
      f'  rw [{name}P{e}]',
      f'  decide +kernel',
      f'#print axioms {name}Safe']
    return '\n'.join(lines)
s=s.replace('namespace BB6.Agent10Raw133F15X22','namespace BB6.Agent10Raw133F15X22',1)
header='open BB6.Agent47WeightedHalt BB6.Agent19HardRoot BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit\n'
for i,e,k in [(3,83342,79),(4,73228,73),(20,63114,67)]:
    old=f'.closed (.cycle {e} {k} true (242))'
    assert s.count(old)==1
    s=s.replace(old,f'.bounded long{i}Table 1000000 long{i}Safe')
    header+=generate(i,e,k)+'\n'
s=s.replace('def kid22S19S10 : Cut',header+'\ndef kid22S19S10 : Cut',1)
p.write_text(s)

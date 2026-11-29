#!/usr/bin/env python3
"""Replace a single-root level with bounded, source-checked scan segments."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('dag',type=Path);p.add_argument('out',type=Path);p.add_argument('--tag',required=True);p.add_argument('--chunk',type=int,default=64);a=p.parse_args()
rows=[];levels={};ids={}
for i,line in enumerate(a.dag.read_text().splitlines()):
 n,q,h,w,Q,H,W,k,c,*refs=line.split();n,q,h,Q,H,k,c=map(int,(n,q,h,Q,H,k,c));assert len(refs)==c and len(w)==len(W)==n
 d=(n,(q,h+1,int(w[::-1],2)),(Q,H+1,int(W[::-1],2)),k,list(map(int,refs)))
 rows.append(d);ids[i]=levels.get(n,0);levels[n]=ids[i]+1
n,z,end,cost,refs=rows[-1];assert n>1 and levels[n]==1 and refs
m=n//2;mask=(1<<m)-1;ns=f'BB6.Agent50HierBlock.{a.tag}';base=f'Hier{a.tag}W{n}';prev=f'Hier{a.tag}W{m}'
loc=lambda z:f'⟨{z[0]},{z[1]},{z[2]}⟩'
header=lambda deps:'\n'.join('import '+d for d in deps)+f'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller\n'
parts=[];used=[];k0=0;start=z
for j in range(0,len(refs),a.chunk):
 cstart=z;cks=0;crefs=refs[j:j+a.chunk]
 for r in crefs:
  width,entry,exit,ck,_=rows[r];assert width==m
  q,h,w=z;Q,H,W=exit;assert 0<h<=n and 0<=H<=m+1 and 0<=W<=mask
  if h<=m:
   assert entry==(q,h,w&mask);z=(Q,H,W+((w>>m)<<m))
  else:
   assert entry==(q,h-m,w>>m);z=(Q,H+m,(w&mask)+(W<<m))
  cks+=ck
 k0+=cks
 i=j//a.chunk;name=f'rootSeg{i}';parts.append((name,cstart,z,cks));used.append(name)
 # Individual imports limit peak Lean elaboration memory.
 module=f'{base}Seg{i:04d}'
 src=header([prev])+f'theorem {name} : Good table {n} ⟨{loc(cstart)},{loc(z)},{cks}⟩ :=\n  scan_sound bankGood{m} {loc(cstart)} {loc(z)} {cks} [{",".join(str(ids[r]) for r in crefs)}] (by decide)\nend {ns}\n'
 (a.out/(module+'.lean')).write_text(src)
assert z==end and k0==cost
root=header([f'{base}Seg{i:04d}' for i in range(len(parts))])+'''theorem good_join {p : PartialMachine} {n : Nat} {a b c : Local} {k l total : Nat}
    (hk : k+l=total) (h : Good p n ⟨a,b,k⟩) (h' : Good p n ⟨b,c,l⟩) : Good p n ⟨a,c,total⟩ := by
  subst total
  intro L R
  exact join0 (h L R) (h' L R)
'''
def join(a,b):
 global root
 if b-a==1:return parts[a]
 c=(a+b)//2;left,A,B,k=join(a,c);right,B1,C,l=join(c,b);assert B==B1
 name=f'rootJoin{a}_{b}'
 root+=f'theorem {name} : Good table {n} ⟨{loc(A)},{loc(C)},{k+l}⟩ :=\n  @good_join table {n} {loc(A)} {loc(B)} {loc(C)} {k} {l} {k+l} rfl {left} {right}\n'
 return name,A,C,k+l
name,A,C,k=join(0,len(parts));assert (A,C,k)==(start,end,cost)
s=f'⟨{loc(start)},{loc(end)},{cost}⟩'
root+=f'def bank{n} : Bank := Bank.leaf {s} []\ntheorem bankGood{n} : BankGood table {n} bank{n} := leaf_good table {n} {s} [] {name}\n#print axioms bankGood{n}\nend {ns}\n'
(a.out/(base+'.lean')).write_text(root)
print(f'width {n}: root refs {len(refs)}, segments {len(parts)}, checked exact endpoint and cost')

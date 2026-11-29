#!/usr/bin/env python3
"""Exact D10C0 late first-hole and translated-cycle proof generator.
All candidate run states are untrusted: Lean checks every segment.
"""
from pathlib import Path
import sys
from gen_word_arrival import generate as generate_word_arrival
from gen_word_cycle import generate as generate_word_cycle
ROOT=Path(sys.argv[1]);OUT=Path(sys.argv[2]);OUT.mkdir(parents=True,exist_ok=True)
NS=ROOT.name.upper(); B=int(sys.argv[3]); extra={}
if len(sys.argv)>4:
 for line in Path(sys.argv[4]).read_text().splitlines():
  a=line.split();extra[int(a[0])]=a
header='''import D1DirectTraceCycle
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole
open BB6.Agent6D1Direct BB6.Agent6D1DirectTraceCycle BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree
open BB6.Agent6NormalizedPrefix BB6.Agent3PackedCycle BB6.Agent6D1TreeTools BB6.Agent10ZipAudit
'''
def step(p,z):
 q,l,r,h=z;v=p[2*q+l%2];assert v<24,(q,l%2,h)
 w=v//2%2
 return (v//4,r%2+2*(w+2*(l//2)),r//2,h+1) if v%2 else (v//4,l//2,w+2*r,h-1)
def lit(z):
 q,l,r,h=z;return f'⟨⟨{q},{hex(l)},{hex(r)}⟩,({h})⟩'
def prefix(i,p):
 x=sum(v<<(5*j) for j,v in enumerate(p));return [f'namespace {NS}.H{i}',f'def ctr : PartialMachine := FAR.fromCodes {p}',f'def packed : Nat := {x}']
def suffix(i):return ['#print axioms cover',f'end {NS}.H{i}']
lines=[];manifest=[]
for line in (ROOT/'recipes.tsv').read_text().splitlines():
 a=line.split();i=int(a[0]);kind=a[1];p=list(map(int,a[-1].split(',')))
 if kind=='open':
  assert i in extra and extra[i][-1]==a[-1], (i,p)
  a=extra[i];kind=a[1]
 if kind=='hole':
  n,s=map(int,a[2:4]);assert p.count(24)==1 and p[s]==24 and n+6<=B
  if n >= 20000:
   generate_word_arrival(OUT/f'{NS}Late{i}.lean',NS,i,n,s,B,p)
   manifest.append((i,kind,n,s,p))
   continue
  z=(0,0,0,0);t=0;last='startH';lastproof=None;body=prefix(i,p)
  for k in range(0,n,512):
   length=min(512,n-k)
   for _ in range(length):z=step(p,z)
   t+=length;name=f'c{t}';proof=f'r{t}';body += [f'def {name} : H := {lit(z)}',f'theorem {proof} : runD packed {length} {last} = some {name} := by decide +kernel']
   if lastproof is not None:
    reached=f'a{t}';body.append(f'theorem {reached} : runD packed {t} startH = some {name} := join {lastproof} {proof}');lastproof=reached
   else:lastproof=proof
   last=name
  assert z[0]*2+z[1]%2==s and p[s]==24
  sb=f'({s//2},{str(bool(s%2)).lower()})'
  body += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  last_cover {B} {p} packed 6 {n} {sb} {last} (by decide) (by decide) (by decide) (by decide) {lastproof} (by decide +kernel)']
  if NS=='D10C0' and i==283:
   body += [f'theorem sharp : Cover (WeightedBound {n+1}) ctr :=',f'  last_cover {n+1} {p} packed 6 {n} {sb} {last} (by decide) (by decide) (by decide) (by decide) {lastproof} (by decide +kernel)', '#print axioms sharp']
  body += suffix(i);manifest.append((i,kind,n,s,p,z));(OUT/f'{NS}Late{i}.lean').write_text(header+'\n'.join(body)+'\n')
 elif kind=='gap1381':
  assert p==[7,1,11,24,14,19,10,13,20,16,23,3] and i==1381
  body=prefix(i,p)+[f'theorem cover : Cover (WeightedBound {B}) ctr := BB6.Agent6H1381.cover {B}']+suffix(i)
  (OUT/f'{NS}Late{i}.lean').write_text('import D1H1381\n'+header+'\n'.join(body)+'\n')
  manifest.append((i,kind,p))
 elif kind=='pump':
  code=int(a[2]);assert p==[7,19,11,code,14,3,10,13,23,16,1,24] and code in (7,8)
  body=prefix(i,p)+[f'theorem cover : Cover (WeightedBound {B}) ctr := BB6.Agent6D1TenPump.P{code}.cover {B}']+suffix(i)
  (OUT/f'{NS}Late{i}.lean').write_text(f'import D1TenPump{code}\n'+header+'\n'.join(body)+'\n')
  manifest.append((i,kind,code,p))
 elif kind=='cycle':
  e,k,d,b=map(int,a[2:6]);body=prefix(i,p)
  if e+k>20000:
   generate_word_cycle(OUT/f'{NS}Late{i}.lean',NS,i,e,k,d,b,B,p)
   manifest.append((i,kind,e,k,d,b,p))
   continue
  if e+k<=20000:
   body += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  BB6.Agent6D1Direct.cover {B} {p} packed 6 (.closed (.cycle {e} {k} {str(bool(d)).lower()} ({b}))) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)']
  else:
   z=(0,0,0,0);last='startH';acc=None;t=0
   for j in range(0,e,512):
    length=min(512,e-j)
    for _ in range(length):z=step(p,z)
    t+=length;name=f'c{t}';proof=f'r{t}';body += [f'def {name} : H := {lit(z)}',f'theorem {proof} : runD packed {length} {last} = some {name} := by decide +kernel']
    if acc:
     new=f'a{t}';body.append(f'theorem {new} : runD packed {t} startH = some {name} := join {acc} {proof}');acc=new
    else:acc=proof
    last=name
   start=last;entry=acc;acc=None;direction=str(bool(d)).lower();t=0
   for j in range(0,k,512):
    length=min(512,k-j)
    for _ in range(length):
     assert (z[3]>=b if d else z[3]<=b),(i,z,b)
     z=step(p,z)
    t+=length;name=f'w{t}';proof=f'v{t}';body += [f'def {name} : H := {lit(z)}',f'theorem {proof} : windowD packed {direction} ({b}) {length} {last} = some {name} := by decide +kernel']
    if acc:
     new=f'u{t}';body.append(f'theorem {new} : windowD packed {direction} ({b}) {t} {start} = some {name} := window_join {acc} {proof}');acc=new
    else:acc=proof
    last=name
   body += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  cycle_cover {B} {p} packed 6 {e} {k} {direction} ({b}) {start} {last} (by decide) (by decide) (by decide) (by decide) {entry} {acc} (by decide) (by decide +kernel)']
  body+=suffix(i);manifest.append((i,kind,e,k,d,b,p));(OUT/f'{NS}Late{i}.lean').write_text(header+'\n'.join(body)+'\n')
for x in manifest: print(*x)

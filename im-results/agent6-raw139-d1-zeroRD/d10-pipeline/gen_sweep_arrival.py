#!/usr/bin/env python3
"""Generate kernel-checkable first-hole proofs using uniform one-/two-state sweeps.
The trace generator is not trusted: Lean checks each macro and its exact cost.
Usage: gen_sweep_arrival.py OUTPUT NS ID N SLOT B TABLE
"""
import sys
from pathlib import Path

def step(p,z):
 q,l,r,h=z;v=p[2*q+l%2];assert v<24,(q,l%2,h)
 w=v//2%2
 return (v//4,r%2+2*(w+2*(l//2)),r//2,h+1) if v%2 else (v//4,l//2,w+2*r,h-1)
def pref(b,n,u):return (u<<n)+b*((1<<n)-1)
def runlen(x,b,cap):
 y=x+1 if b else x
 return min(cap,(y&-y).bit_length()-1) if y else cap
def find(p,z,cap):
 q,l,r,h=z;b=l%2;v=p[2*q+b];assert v<24
 t=v//4;w=v//2%2;right=v%2
 n=runlen(r if right else l,b,cap)
 period=1 if t==q else 2 if p[2*t+b]==4*q+2*w+right else 0
 if period and (n//period)*period>=4:
  n=n//period*period
  u=(q,2*pref(w,n,l//2)+b,r>>n,h+n) if right else (q,l>>n,pref(w,n,r),h-n)
  a=f'.{"right" if right else "left"}{"2" if period==2 else ""} {n//period} {b} {w}'+(f' {t}' if period==2 else '')
  return a,n,u
 return '.raw 1',1,step(p,z)
def lit(z):
 q,l,r,h=z;return f'⟨⟨{q},{hex(l)},{hex(r)}⟩,({h})⟩'
def generate(out,ns,i,N,slot,B,p):
 assert p.count(24)==1 and p[slot]==24 and N+6<=B
 packed=sum(v<<(5*j) for j,v in enumerate(p));z=(0,0,0,0);t=0;actions=[];pending=0
 while t<N:
  a,n,u=find(p,z,N-t)
  if a=='.raw 1':
   pending+=1
   if pending==64:actions.append((f'.raw {pending}',pending,u));pending=0
  else:
   if pending:actions.append((f'.raw {pending}',pending,z));pending=0
   actions.append((a,n,u))
  z=u;t+=n
 if pending:actions.append((f'.raw {pending}',pending,z))
 assert z[0]*2+z[1]%2==slot
 print(ns,i,'raw steps',N,'actions',len(actions),'raw',sum(n for a,n,_ in actions if a.startswith('.raw')),'end',z[0],z[1]%2,z[3])
 lines=['import D1SweepMacro','set_option maxHeartbeats 0','set_option maxRecDepth 100000',
 'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole',
 'open BB6.Agent6D1Direct BB6.Agent6D1DirectTraceCycle BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree',
 'open BB6.Agent6NormalizedPrefix BB6.Agent3PackedCycle BB6.Agent6D1TreeTools BB6.Agent10ZipAudit',
 'open BB6.Agent6D1SweepMacro',f'namespace {ns}.H{i}',f'def ctr : PartialMachine := FAR.fromCodes {p}',f'def packed : Nat := {packed}']
 t=0;prev='startH';proof=None
 for j in range(0,len(actions),16):
  group=actions[j:j+16];n=sum(x[1] for x in group);t+=n;c=f'c{t}';a=f'acts{t}';r=f'r{t}'
  lines += [f'def {c} : H := {lit(group[-1][2])}',f'def {a} : List Action := ['+', '.join(x[0] for x in group)+']',f'theorem {r} : runD packed {n} {prev} = some {c} :=',f'  eval_sound packed {a} {prev} {c} (by decide +kernel)']
  if proof:
   acc=f'a{t}';lines += [f'theorem {acc} : runD packed {t} startH = some {c} := join {proof} {r}'];proof=acc
  else:proof=r
  prev=c
 sb=f'({slot//2},{str(bool(slot%2)).lower()})'
 lines += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  last_cover {B} {p} packed 6 {N} {sb} {prev} (by decide) (by decide) (by decide) (by decide) {proof} (by decide +kernel)', '#print axioms cover',f'end {ns}.H{i}']
 Path(out).write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
 out,ns,i,N,s,B,table=sys.argv[1:];generate(out,ns,int(i),int(N),int(s),int(B),list(map(int,table.split(','))))

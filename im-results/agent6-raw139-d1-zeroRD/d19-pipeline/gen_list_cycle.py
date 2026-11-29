#!/usr/bin/env python3
"""Prove a rightward cycle at its leftmost visited head using arbitrary left suffix.
All emitted primitive trace fragments are kernel-checked by rfl."""
import sys
from pathlib import Path

def lit(xs):return '['+','.join('true' if x else 'false' for x in xs)+']'
def conf(q,l,r,tail=False):return f'⟨{q},{lit(l)}'+('++L' if tail else '')+f',{lit(r)}⟩'
def step(p,q,l,r,tail=False):
 if tail:assert l
 a=l[0] if l else 0;v=p[2*q+a];assert v<24;q=v//4;w=v//2%2
 if v%2:return q,[r[0] if r else 0,w]+l[1:],r[1:]
 else:
  if tail:assert len(l)>1
  return q,l[1:],[w]+r

def gen(out,ns,i,e,k,B,p):
 lines=['import D19ListCycle','import FARCheck','set_option maxHeartbeats 0','set_option maxRecDepth 100000','open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay BB6.Agent6D19ListCycle',f'namespace {ns}.H{i}',f'def p : PartialMachine := FAR.fromCodes {p}','def c0 : Z0 := project start']
 q=0;l=[];r=[];prev='c0';t=0;proof=None
 while t<e:
  n=min(128,e-t)
  for _ in range(n):q,l,r=step(p,q,l,r)
  t+=n;c=f'c{t}';f=f'r{t}';lines += [f'def {c} : Z0 := '+conf(q,l,r),f'theorem {f} : run0 p {n} {prev} = some {c} := by rfl']
  if proof:
   acc=f'a{t}';lines += [f'theorem {acc} : run0 p {t} c0 = some {c} := join0 {proof} {f}'];proof=acc
  else:proof=f
  prev=c
 q0=q;a=l[0];L0=l[1:];R=r[:];entry=proof;l=[a];t=0;proof=None;prev='d0';lines += [f'def L0 : List Bool := {lit(L0)}',f'def R : List Bool := {lit(R)}',f'def d0 (L : List Bool) : Z0 := ⟨{q0},{str(bool(a)).lower()}::L,R⟩']
 while t<k:
  n=min(128,k-t)
  for _ in range(n):q,l,r=step(p,q,l,r,True)
  t+=n;c=f'd{t}';f=f's{t}';lines += [f'def {c} (L : List Bool) : Z0 := '+conf(q,l,r,True),f'theorem {f} (L : List Bool) : run0 p {n} ({prev} L) = some ({c} L) := by rfl']
  if proof:
   acc=f'b{t}';lines += [f'theorem {acc} (L : List Bool) : run0 p {t} (d0 L) = some ({c} L) := join0 ({proof} L) ({f} L)'];proof=acc
  else:proof=f
  prev=c
 assert q==q0 and l[0]==a and R==r,(q,q0,l[0],a,len(R),len(r))
 lines += [f'def W : List Bool := {lit(l[1:])}',f'theorem cover : Cover (WeightedBound {B}) p :=',f'  cover_of_cycle p {B} {e} {k} {q0} {str(bool(a)).lower()} L0 R W (by decide) {entry} {proof}', '#print axioms cover',f'end {ns}.H{i}']
 Path(out).write_text('\n'.join(lines)+'\n');print(i,'entry',e,'period',k,'delta',len(l)-1,'source bytes',Path(out).stat().st_size)
if __name__=='__main__':
 out,ns,i,e,k,B,p=sys.argv[1:];gen(out,ns,int(i),int(e),int(k),int(B),list(map(int,p.split(','))))

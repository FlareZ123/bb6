#!/usr/bin/env python3
"""Generate frontier-to-exception proofs from finite GPath certificates.
Usage: python3 gen_phase_prefixes.py [output-file]
"""
import sys
from pathlib import Path
from suffix_acceleration import T,TABLE
from gen_finite_calls import bl,bools
DATA=[(0,10,23572119538),(1,2,1654991712),(0,4,910086158573),(0,3,30698655160586)]
def cfg(q,i,b,cut,maxphys,var):
 ph=-4*i-q%4
 def bit(p):
  idx=(-p)//4;off=(-p)%4
  return (b[idx]>>(3-off))&1
 left=[bit(p) for p in range(ph,-4*cut,-1)]
 right=[bit(p) for p in range(ph+1,maxphys+1)]
 l='('+bools(left)+'++'+bl(b[cut]>>3)+'::'+var+')' if left else '('+bl(b[cut]>>3)+'::'+var+')'
 return f'(⟨{q//4},{l},{bools(right)}⟩ : Z0)'
def generate(mode,n0,N,idx,with_data=False):
 n=n0;budget=N-1;v='s';seq=[];pre=[];splitid=0;h='h';rem=budget
 def consume(k):
  nonlocal splitid,h,v,rem
  assert k<=rem
  splitid+=1;u=f's{splitid}';hh=f'h{splitid}';rest=f'r{splitid}'
  pre.append(f'  obtain ⟨{u},{hh},{rest}⟩ := Path.split {k} {rem-k} {h}')
  h=rest;rem-=k
  old=v;v=u;return old,u,hh
 def front(n,var):return f'frontB {n-1} {var}' if mode else f'ent B 6 (sixes {n-1} ++ false::{var}) []'
 start=front(n,'s')
 while budget>=3**(n-1+mode):
  k=3**(n-1+mode);old,new,hh=consume(k);budget-=k
  seq.append((front(n+1,new),f'finite_frontier{"B" if mode else "A"} {n-1} {old} {new} {hh}'));n+=1
 cut=n+3*mode;b=([3,3,0] if mode else [])+[6]*n+[1];q=4+mode;i=0;maxphys=-mode
 for j in range(10000):
  assert 0<=i<=cut
  if i==cut and q==12:
   if budget==0:break
   old,new,hh=consume(1);budget-=1
   ph=-4*i;rb=(b[i-1]&1)==1;right=[]
   for p in range(ph+2,maxphys+1):right.append((b[(-p)//4]>>(3-(-p)%4))&1)
   i-=1;q=23;dest=cfg(q,i,b,cut,maxphys,new);seq.append((dest,f'Path.single {hh} {bl(rb)} {bools(right)}'));continue
  if 3*mode<=i<cut and q in (4,8,12):
   k=cut-i;typ=None
   if b[i:cut]==[6]*k and q in (4,12):typ='P' if q==4 else 'Q'
   if b[i:cut]==[2]+[6]*(k-1) and q==8:typ='R'
   if typ:
    num=3**(k-1)*(2 if typ=='Q' else 1)
    if num<=budget:
     old,new,hh=consume(num);budget-=num
     ph=-4*i;right=[(b[(-p)//4]>>(3-(-p)%4))&1 for p in range(ph+1,maxphys+1)]
     assert right
     b[i]=2;i-=1;q=7;dest=cfg(q,i,b,cut,maxphys,new)
     proj={'P':'1','Q':'2.1','R':'2.2'}[typ]
     seq.append((dest,f'(finite_all_sizes {k-1}).{proj} {old} {new} {hh} {bl(right[0])} {bools(right[1:])}'));continue
  tr=T[q,b[i]];assert tr is not None
  q2,d,b2,c=tr
  x,y=divmod(q,4);z=b[i]
  for _ in range(c):
   bit=(z>>(3-y))&1;w,dr,p=TABLE[6*x+3*bit:6*x+3*bit+3];z=(z&~(1<<(3-y)))|(int(w)<<(3-y));y+=1 if dr=='L' else -1;x=ord(p)-65;maxphys=max(maxphys,-4*i-y)
  q=q2;b[i]=b2;i+=d;dest=cfg(q,i,b,cut,maxphys,v);seq.append((dest,f'⟨{c},by decide,rfl⟩'))
 else:raise RuntimeError('cap')
 assert rem==budget==0 and q==12 and i==cut
 goal=cfg(q,i,b,cut,maxphys,'t');pre.append(f'  have ht : {v}=t := Path.zero {h}');pre.append(f'  subst t')
 out=[f'theorem phase{idx}_prefix (s t : List Bool) (h : GPath {N-1} s t) :',f'    Exec ({start}) {goal} := by']+pre+['  calc']
 for j,(dest,proof) in enumerate(seq):out.append(f'    {start if j==0 else "_"} ⟹₅₀ {dest} := {proof}')
 out.append(f'#print axioms phase{idx}_prefix')
 result='\n'.join(out)
 if with_data:
  ph=-4*i-q%4
  def bit(p):
   j=(-p)//4;off=(-p)%4
   return (b[j]>>(3-off))&1
  left=[bit(p) for p in range(ph,-4*cut,-1)]
  right=[bit(p) for p in range(ph+1,maxphys+1)]
  return result,goal,n,len(seq),{'q':q,'i':i,'cut':cut,'maxphys':maxphys,'left':left,'right':right,'sentinel':(b[cut]>>3)&1}
 return result,goal,n,len(seq)
if __name__=='__main__':
 out=['import FiniteCertificateCore','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace BB6.Agent50F344Finite','open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller']
 for i,(mode,n,N) in enumerate(DATA):
  s,g,n,k=generate(mode,n,N,i);print(i,g,n,k);out.append(s)
 out.append('end BB6.Agent50F344Finite')
 Path(sys.argv[1] if len(sys.argv)>1 else 'PhasePrefixes.lean').write_text('\n\n'.join(out))

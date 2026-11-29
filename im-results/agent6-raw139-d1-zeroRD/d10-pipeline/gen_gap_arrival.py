#!/usr/bin/env python3
"""Use the proved uniform-gap macro where possible; all output is kernel checked."""
from gen_sweep_arrival import *

def find_gap(p,z,cap):
 q,l,r,h=z
 if r or not l:return None
 t=p[2*q]//4
 if p[2*q]!=4*t+2 or p[2*t]!=4*q+2 or p[2*q+1]!=4*q+1:return None
 zeros=runlen(l,0,cap)
 if zeros%2:return None
 n=zeros//2;u=l>>zeros;k=0;cost=0
 while u%8==1 and cost+4*(n+2*k)+1<=cap:
  cost+=4*(n+2*k)+1;k+=1;u>>=3
 if not k:return None
 return q,t,k,n,u,cost,(q,u<<(2*(n+2*k)),0,h+k)

def gen(out,ns,i,N,slot,B,p):
 packed=sum(v<<(5*j) for j,v in enumerate(p));z=(0,0,0,0);t=0;actions=[];pending=[]
 def flush():
  if pending:
   actions.append(('sweep',pending[:],sum(a[1] for a in pending),pending[-1][2]));pending.clear()
 while t<N:
  g=find_gap(p,z,N-t)
  if g:
   flush();q,v,k,n,u,cost,z=g;actions.append(('gap',(q,v,k,n,u,z[3]-k),cost,z));t+=cost
  else:
   a,n,z=find(p,z,N-t);t+=n
   if pending and a=='.raw 1' and pending[-1][0].startswith('.raw ') and pending[-1][1]<64:
    m=pending[-1][1]+1;pending[-1]=(f'.raw {m}',m,z)
   else:pending.append((a,n,z))
   if len(pending)==12:flush()
 flush();assert z[0]*2+z[1]%2==slot
 print('N',N,'groups',len(actions),'gap groups',sum(a[0]=='gap' for a in actions),'gap cost',sum(a[2] for a in actions if a[0]=='gap'))
 lines=['import D1GapSweep','set_option maxHeartbeats 0','set_option maxRecDepth 100000', 'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole','open BB6.Agent6D1Direct BB6.Agent6D1DirectTraceCycle BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree','open BB6.Agent6NormalizedPrefix BB6.Agent3PackedCycle BB6.Agent6D1TreeTools BB6.Agent10ZipAudit','open BB6.Agent6D1SweepMacro BB6.Agent6D1GapSweep',f'namespace {ns}.H{i}',f'def ctr : PartialMachine := FAR.fromCodes {p}',f'def packed : Nat := {packed}']
 t=0;prev='startH';proof=None
 for kind,args,n,z in actions:
  t+=n;c=f'c{t}';r=f'r{t}';lines+=[f'def {c} : H := {lit(z)}']
  if kind=='gap':
   q,v,k,j,u,h=args
   lines+=[f'theorem {r} : runD packed {n} {prev} = some {c} :=',f'  gap_repeat packed {q} {v} (by decide) (by decide) (by decide) {k} {j} {hex(u)} ({h})']
  else:
   a=f'acts{t}';lines+=[f'def {a} : List Action := ['+', '.join(x[0] for x in args)+']',f'theorem {r} : runD packed {n} {prev} = some {c} :=',f'  eval_sound packed {a} {prev} {c} (by decide +kernel)']
  if proof:
   acc=f'a{t}';lines += [f'theorem {acc} : runD packed {t} startH = some {c} := join {proof} {r}'];proof=acc
  else:proof=r
  prev=c
 sb=f'({slot//2},{str(bool(slot%2)).lower()})';lines += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  last_cover {B} {p} packed 6 {N} {sb} {prev} (by decide) (by decide) (by decide) (by decide) {proof} (by decide +kernel)', '#print axioms cover',f'end {ns}.H{i}'];Path(out).write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
 out,ns,i,N,s,B,table=sys.argv[1:];gen(out,ns,int(i),int(N),int(s),int(B),list(map(int,table.split(','))))

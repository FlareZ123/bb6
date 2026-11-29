#!/usr/bin/env python3
"""Safe witness quotient by identical joint-state outputs and push congruence.
The input and output are untrusted; Lean independently checks the final witness.
"""
from pathlib import Path
import sys

def parse(line,p=2):
 a=line.split();t=a[0];n=int(a[p]);j=p+1;graphs=[]
 for _ in range(2):
  dim=int(a[j]);j+=1;D=[];E=[]
  for v in a[j:j+dim]:
   ds,ins=v.split(':');D.append(tuple(map(int,ds.split(','))));E.append(set(tuple(map(int,e.split(','))) for e in ins.rstrip(';').split(';') if e))
  j+=dim;graphs.append((D,E))
 S={tuple(map(int,x.split(','))) for x in a[j].rstrip(';').split(';') if x};assert len(S)==n
 return t,a[1:p],graphs,S

def dump(t,meta,graphs,S):
 out=[t,*meta,str(len(S))]
 for D,E in graphs:
  out.append(str(len(D)))
  for ds,ins in zip(D,E):out.append(','.join(map(str,ds))+':'+''.join(f'{b},{i};' for b,i in sorted(ins)))
 out.append(''.join(f'{s},{l},{r};' for s,l,r in sorted(S)));return ' '.join(out)+'\n'

def check(t,gs,S):
 assert (0,0,0) in S
 for D,E in gs:assert (0,0) in E[0]
 for s,l,r in S:
  a=t[3*s:3*s+3];assert a!='---';b=int(a[0]);q=ord(a[2])-65;d=int(a[1]=='L');z=[l,r];D,E=gs[d];j=D[z[d]][b];assert (b,z[d]) in E[j]
  for w,k in gs[1-d][1][z[1-d]]:
   u=[0,0];u[d]=j;u[1-d]=k;assert (2*q+w,*u) in S

def quotient(t,gs,S,d):
 D,E=gs[d];n=len(D);sig=[set() for _ in D]
 for s,l,r in S:
  x,y=(l,r) if d==0 else (r,l);sig[x].add((s,y))
 def cls(keys):
  dic={};return [dic.setdefault(key,len(dic)) for key in keys]
 part=cls(map(frozenset,sig));used=[tuple(D[i][b] if (b,i) in E[D[i][b]] else -1 for b in range(2)) for i in range(n)]
 while True:
  new=cls((part[i],*(part[j] if j>=0 else -1 for j in used[i])) for i in range(n))
  if new==part:break
  part=new
 k=max(part)+1;nd=[[-1,-1] for _ in range(k)];ne=[set() for _ in range(k)]
 for i,ds in enumerate(used):
  for b,j in enumerate(ds):
   if j>=0:
    v=part[i];w=part[j];assert nd[v][b] in (-1,w);nd[v][b]=w
 for j,es in enumerate(E):
  for b,i in es:ne[part[j]].add((b,part[i]))
 nd=[tuple(max(0,j) for j in x) for x in nd];ng=list(gs);ng[d]=(nd,ne)
 ns={(s,part[l],r) if d==0 else (s,l,part[r]) for s,l,r in S};check(t,ng,ns);return ng,ns

def minimize(t,gs,S):
 check(t,gs,S)
 while True:
  k=sum(len(g[0]) for g in gs)
  for d in (0,1):gs,S=quotient(t,gs,S,d)
  if sum(len(g[0]) for g in gs)==k:return gs,S

if __name__=='__main__':
 p=int(sys.argv[3]) if len(sys.argv)>3 else 2
 old=new=count=maxn=0
 with open(sys.argv[2],'w') as f:
  for line in Path(sys.argv[1]).read_text().splitlines():
   t,meta,gs,S=parse(line,p);g,s=minimize(t,gs,S);old+=len(S);new+=len(s);count+=1;maxn=max(maxn,len(s));f.write(dump(t,meta,g,s))
 print('certificates',count,'joint states before',old,'after',new,'largest',maxn)

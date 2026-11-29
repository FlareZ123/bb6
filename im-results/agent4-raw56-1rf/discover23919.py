"""Finite framed run-stack certificate for Raw56 leaf 23919.
The discovery stage is untrusted; verify uses only the literal primitive table,
finite inverse edges and replay lengths. No finite-orbit cutoff is a verdict.
"""
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path
import argparse, hashlib, json
TABLE='1RB0LB_1RC---_0RD1RE_1LD1LE_1RF0LE_0RA0RA'
P=[None if t=='---' else (int(t[0]),t[1]=='R',ord(t[2])-65)
   for t in [TABLE.replace('_','')[i:i+3] for i in range(0,36,3)]]
BASE=256

def pair(g,n):
 assert g>0 and 0<n<BASE
 return BASE*g+n

def unpair(x):return divmod(x,BASE)
def inc(L,k):return (L[0]+k,)+L[1:] if L else (k,)
def merge(g,n,h,m,R):return ((g,n),(h,m))+R if h else ((g,n+m),)+R

def normstep(L,R):
 if not R:return inc(L,1),((1,3),),False
 (g,n),*T=R;T=tuple(T)
 assert g>=1 and n>0 and n%3==0
 a=L[0] if L else 0;U=L[1:] if L else ()
 if g==2:raise ValueError('unsafe gap')
 if g==5:return inc(L,1),((1,n+3),)+T,False
 if g>=6:return U,merge(a+4,3,g-6,n,T),False
 if g==1:
  if n%2:b=a+n;L=U
  else:L=inc(L,n);b=None
 elif g==3:
  if n%2:L=(n-1,)+inc(L,2);b=None
  else:L=inc(L,2);b=n-1
 else:
  assert g==4
  if n%2:L=(n+1,)+inc(L,1);b=None
  else:L=inc(L,1);b=n+1
 if b is None:
  return L,((T[0][0]+1,T[0][1]),)+T[1:] if T else (),True
 return L,merge(b,3,T[0][0]-1,T[0][1],T[1:]) if T else ((b,3),),False

def saturate():
 # Bounded prefixes summarize two left and three right run symbols.
 # Inverse transitions retain all possible predecessor summaries.
 N=(2,3);rev=[defaultdict(set),defaultdict(set)]
 wait=[defaultdict(set),defaultdict(set)];seen=set();todo=deque()
 def add(c,l,r):
  x=c,l,r
  if x not in seen:
   seen.add(x);todo.append(x)
   assert len(seen)<1000000,'discovery resource limit, not a verdict'
 def resume(d,w,e):
  c,o=w;x,s=e;l,r=(s,o) if d==0 else (o,s)
  add((*c,x),l,r)
 def pop(d,c,l,r):
  s,o=(l,r) if d==0 else (r,l);w=c,o
  if not s:resume(d,w,(0 if d==0 else (0,0),()));return
  if w not in wait[d][s]:
   wait[d][s].add(w)
   for e in tuple(rev[d][s]):resume(d,w,e)
 def push(d,x,c,l,r):
  s=l if d==0 else r;t=(x,*s[:N[d]-1]);e=x,s
  if e not in rev[d][t]:
   rev[d][t].add(e)
   for w in tuple(wait[d][t]):resume(d,w,e)
  add(c,t,r) if d==0 else add(c,l,t)
 def out(L,R,l,r):add(('put',tuple(L),tuple(R)),l,r)
 def branch(g,n,a,l,r):
  if not g:out((a+1,),((1,3),),l,r)
  elif g==5:out((a+1,),((1,n+3),),l,r)
  elif g>=6:
   out((),((a+4,3),(g-6,n)) if g>6 else ((a+4,n+3),),l,r)
  elif g==1:
   if n%2:pop(1,('finish',(),a+n),l,r)
   else:pop(1,('finish',(a+n,),0),l,r)
  elif g in (3,4):
   inc=2 if g==3 else 1;delta=-1 if g==3 else 1
   if n%2:pop(1,('finish',(n+delta,a+inc),0),l,r)
   else:pop(1,('finish',(a+inc,),n+delta),l,r)
  else:raise ValueError(g)
 def finish(L,b,hn,l,r):
  h,n=hn
  if b:
   R=((b,3),) if not h else merge(b,3,h-1,n,())
  else:R=((h+1,n),) if h else ()
  out(L,R,l,r)
 add(('put',(),((1,3),)),(),())
 while todo:
  c,l,r=todo.popleft();tag=c[0]
  if tag=='put':
   L,R=c[1:]
   if L:push(0,L[-1],('put',L[:-1],R),l,r)
   elif R:push(1,R[-1],('put',(),R[:-1]),l,r)
   else:add(('start',),l,r)
  elif tag=='start':pop(1,('r',),l,r)
  elif tag=='r':
   g,k=c[1];assert g!=2,'unsafe abstract gap'
   pop(0,('lr',g,k),l,r)
  elif tag=='lr':branch(*c[1:],l,r)
  elif tag=='finish':finish(*c[1:],l,r)
  else:raise ValueError(c)
 print('discovery microstates',len(seen))
 return rev,sorted((l,r) for c,l,r in seen if c==('start',))

def encL(L):return '0'+''.join('1'*n+'0' for n in L)
def encR(R,ghost):
 if not ghost:return ''.join('0'*g+'1'*n for g,n in map(unpair,R))
 if not R:return '1'
 g,n=unpair(R[0]);assert g>=2
 return '1'+'0'*(g-1)+'1'*n+encR(R[1:],False)

def frame_step(q,l,r,ol,orr):
 if ol and not l:return None
 mv=P[2*q+(l[0]=='1' if l else 0)]
 if mv is None:return None
 w,d,q=mv;l=l[1:];w=str(w)
 if d:
  if orr and not r:return None
  x=r[0] if r else '0';r=r[1:];l=x+w+l
 else:r=w+r
 return q,l,r

def same(x,y,o):return x==y if o else x.rstrip('0')==y.rstrip('0')
def frame_run(q,l,r,ol,orr,k):
 for _ in range(k):
  v=frame_step(q,l,r,ol,orr);assert v is not None,'unknown read or hole'
  q,l,r=v
 return q,l,r

def find_clock(lp,rp,lo,ro,gi,go):
 q,l,r=4,encL(lp),encR(rp,gi);ol=len(lp)==2;orr=len(rp)==3
 for k in range(1,10000):
  v=frame_step(q,l,r,ol,orr);assert v is not None,'frame overread or hole'
  q,l,r=v
  if q==4 and same(l,encL(lo),ol) and same(r,encR(ro,go),orr):return k
 raise ValueError('no return',lp,rp,lo,ro,gi,go)

def discover():
 rev,starts=saturate();states=[sorted(set(d)|{()}) for d in rev]
 ids=[{s:i for i,s in enumerate(ss)} for ss in states]
 E=[sorted((ids[d][t],x if d==0 else pair(*x),ids[d][s])
           for t,es in rev[d].items() for x,s in es) for d in range(2)]
 A=[];W=[]
 for l,r in starts:
  lo,ro,go=normstep(l,r);g,n=r[0] if r else (0,0)
  rp=tuple(pair(*x) for x in r);ro=tuple(pair(*x) for x in ro)
  for gi in [False,True] if not r or g>=2 else [False]:
   k=find_clock(l,rp,lo,ro,gi,go)
   A.append((ids[0][l],ids[1][r],gi));W.append((l,rp,lo,ro,gi,go,k))
 print('rules',len(W),'max clock',max(x[-1] for x in W),'summary counts',list(map(len,states)))
 return dict(edges=E,sections=A,rules=W)

def verify(c):
 # No discovery functions or macro formulas are called below.
 rev=[defaultdict(set),defaultdict(set)];fwd=[defaultdict(set),defaultdict(set)]
 for d,E in enumerate(c['edges']):
  for t,x,s in E:
   assert t>0 and s>=0 and x>0
   if d==1:
    g,n=unpair(x);assert g>=1 and n>=1
   rev[d][t].add((x,s));fwd[d][x,s].add(t)
 A=set(map(tuple,c['sections']));W={}
 for lp,rp,lo,ro,gi,go,k in c['rules']:
  lp,rp,lo,ro=map(tuple,(lp,rp,lo,ro))
  assert len(lp)<=2 and len(rp)<=3 and k>0
  ol=len(lp)==2;orr=len(rp)==3
  assert not orr or ro # ghost encoding must not consume an unknown first token
  q,l,r=frame_run(4,encL(lp),encR(rp,gi),ol,orr,k)
  assert q==4 and same(l,encL(lo),ol) and same(r,encR(ro,go),orr)
  assert (lp,rp,gi) not in W
  W[lp,rp,gi]=lo,ro,go
 @lru_cache(None)
 def pops(d,s,k):
  if s==0:return (((),0),)
  if k==0:return (((),s),)
  return tuple(set(((x,*xs),u) for x,t in rev[d][s] for xs,u in pops(d,t,k-1)))
 @lru_cache(None)
 def pushes(d,xs,s):
  T={s}
  for x in reversed(xs):T={t for u in T for t in fwd[d][x,u]}
  return T
 q,l,r=frame_run(0,'','',False,False,7)
 assert q==4 and same(l,encL(()),False) and same(r,encR((pair(1,3),),False),False)
 assert any((0,j,False) in A for j in pushes(1,(pair(1,3),),0))
 count=0
 for i,j,gi in A:
  for lp,lt in pops(0,i,2):
   for rp,rt in pops(1,j,3):
    lo,ro,go=W[lp,rp,gi]
    assert any((u,v,go) in A for u in pushes(0,lo,lt) for v in pushes(1,ro,rt))
    count+=1
 print('verified',len(W),'primitive framed rules;',count,'tail combinations;',len(A),'sections;',sum(map(len,c['edges'])),'edges')

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('file',type=Path);p.add_argument('--read',action='store_true');a=p.parse_args()
 if a.read:c=json.loads(a.file.read_text())
 else:c=discover()
 verify(c)
 raw=json.dumps(c,separators=(',',':')).encode();print('sha256',hashlib.sha256(raw).hexdigest())
 if not a.read:a.file.write_bytes(raw)

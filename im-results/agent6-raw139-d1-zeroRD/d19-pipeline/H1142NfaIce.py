#!/usr/bin/env python3
"""Experimental negative-witness-guided NFA abstraction, no verdict unless
H1142EmitCertificate.py and Lean accept the resulting invariant. Each merge
is checked against the growing finite-predecessor bad language. Usage:
python H1142NfaIce.py DEPTH RNG_SEED POSITIVE_PREFIX_LENGTH [ITERATIONS]
"""
from H1142Regular import C0,F1,relation,determinize,minimize as _minimize
from collections import defaultdict
from time import monotonic
import random,sys,json

def minimize(g,f):return _minimize(g,f)
def all_marked(a):return [{0:0,1:0,a:1},{0:1,1:1}],{1}
def preimage(A,R):
 g,f=A;r,F=R
 def edges(st):
  s,t=st
  for (a,b),u in r[t].items():
   if b in g[s]:yield a,(g[s][b],u)
 return determinize([(0,0)],edges,lambda st:st[0] in f and st[1] in F)

def union(a,b):
 g,f=a;h,e=b;states=[(0,0)];ids={(0,0):0};out=[];fs=set()
 for i,(s,t) in enumerate(states):
  if s in f or t in e:fs.add(i)
  d={};x=g[s] if s>=0 else {};y=h[t] if t>=0 else {}
  for c in x.keys()|y.keys():
   u=(x.get(c,-1),y.get(c,-1))
   if u not in ids:ids[u]=len(states);states.append(u)
   d[c]=ids[u]
  out.append(d)
 return minimize(out,fs)


def words_dfa(W):
 # union zero-padding closure of words; all words one mark
 g=[{0:0}];fs=set()
 for w in W:
  w=w.strip(b'\0');s=0
  for a in w:
   if a not in g[s]:g[s][a]=len(g);g.append({})
   s=g[s][a]
  fs.add(s)
 # append trailing zeros without accepting extensions of a final prefix incorrectly
 # use NFA accepting at a shared sink with zero self-loop, nondeterministic zero edge
 G=[defaultdict(set,{a:{j} for a,j in d.items()}) for d in g];sink=len(G);G.append({0:{sink}})
 for i in fs:G[i][0].add(sink)
 F=fs|{sink};states=[frozenset({0})];ids={states[0]:0};out=[];acc=set()
 for i,S in enumerate(states):
  if S&F:acc.add(i)
  E=defaultdict(set)
  for s in S:
   for a,T in G[s].items():E[a].update(T)
  d={}
  for a,T in E.items():
   U=frozenset(T)
   if U not in ids:ids[U]=len(states);states.append(U)
   d[a]=ids[U]
  out.append(d)
 return minimize(out,acc)


# left includes head, nearest first; least significant bit nearest head.
def c(l,r):
 while l&1: l>>=1; r<<=1
 return l,r

def a(l,r):
 if l&1:
  if r&1:return None
  return c((l>>1)*8+2+(r>>1&1),r>>2)
 l>>=1
 while r&1:l<<=1;r>>=1
 return c(l*8+6+(r>>1&1),r>>2)
def e(l,r):
 while True:
  if l&1:return a((l>>1)*4+(r&1),r>>1)
  if l&2:l>>=2;r=r*4+2
  else:return c((l>>2)*4+3,r)
def d(l,r):
 while l&1:l=(l>>1)*4+(r&1);r>>=1
 return e((l>>1)*4+2+(r&1),r>>1)
def step(l,r):return d(l>>1,2*r+1)
def fmt(x):return bin(x)[2:][::-1] if x else '-'

def nfa(A):return ([{a:{t} for a,t in d.items()} for d in A[0]],A[1])
def trim(A):
 g,f=A;rev=[set() for _ in g]
 for i,d in enumerate(g):
  for T in d.values():
   for t in T:rev[t].add(i)
 live=set(f);todo=list(f)
 for t in todo:
  for i in rev[t]-live:live.add(i);todo.append(i)
 if 0 not in live:return ([{}],set())
 order=[0];ix={0:0}
 for s in order:
  for T in g[s].values():
   for t in sorted(T&live):
    if t not in ix:ix[t]=len(order);order.append(t)
 return ([{a:{ix[t] for t in T if t in ix} for a,T in g[s].items() if T&live} for s in order],{ix[t] for t in f if t in ix})

def phase(A):
 g,f=A;ph=[None]*len(g);ph[0]=False;todo=[0]
 for s in todo:
  for a,T in g[s].items():
   for t in T:
    p=ph[s] or a==C0
    if ph[t] is None:ph[t]=p;todo.append(t)
    else:assert ph[t]==p
 return ph

def disjoint(A,B):
 g,f=A;h,e=B;todo=[(0,0)];seen=set(todo)
 for s,t in todo:
  if s in f and t in e:return False
  for a in g[s].keys()&h[t].keys():
   for u in g[s][a]:
    p=u,h[t][a]
    if p not in seen:seen.add(p);todo.append(p)
 return True

def merge(A,B,rng,passes=1000):
 for _ in range(passes):
  g,f=A;n=len(g);ph=phase(A);pairs=[(i,j) for i in range(n) for j in range(i+1,n) if ph[i]==ph[j]]
  rng.shuffle(pairs);pairs.sort(key=lambda p: (int((p[0] in f)!=(p[1] in f)),len(g[p[0]].keys()^g[p[1]].keys())))
  for i,j in pairs:
   def norm(s):return i if s==j else s
   N=[{a:{norm(t) for t in T} for a,T in d.items()} for d in g]
   for a,T in N[j].items():N[i].setdefault(a,set()).update(T)
   C=N,{norm(s) for s in f}
   if disjoint(C,B):A=trim(C);break
  else:return A
 return A

def post(A,R):
 g,f=A;r,F=R;todo=[(0,0)];ix={todo[0]:0};out=[];acc=set()
 for i,(s,t) in enumerate(todo):
  if s in f and t in F:acc.add(i)
  d=defaultdict(set)
  for (a,b),v in r[t].items():
   for u in g[s].get(a,()):
    p=u,v
    if p not in ix:ix[p]=len(todo);todo.append(p)
    d[b].add(ix[p])
  out.append(d)
 return trim((out,acc))

def join(A,Y):
 g,f=A;h,e=Y;n=len(g)+1;G=[defaultdict(set)]+[{a:{t+1 for t in T} for a,T in d.items()} for d in g]+[{a:{t+n for t in T} for a,T in d.items()} for d in h]
 for d in (G[1],G[n]):
  for a,T in d.items():G[0][a].update(T)
 F={t+1 for t in f}|{t+n for t in e}
 if 0 in f or 0 in e:F.add(0)
 return trim((G,F))

def negative(A,R,B,cap=50):
 g,f=A;r,F=R;h,e=B;todo=[(0,0,0)];ix={todo[0]:0};parent=[None];found=set()
 for i,(s,t,u) in enumerate(todo):
  if s in f and t in F and u in e:
   x=[];j=i
   while parent[j] is not None:j,a=parent[j];x.append(a)
   found.add(bytes(x[::-1]).strip(b'\0'))
   if len(found)>=cap:break
  for (a,b),v in r[t].items():
   if b not in h[u]:continue
   for k in g[s].get(a,()):
    p=k,v,h[u][b]
    if p not in ix:ix[p]=len(todo);todo.append(p);parent.append((i,a))
 return found

def included_nfa(A,Y):
 # Y subset A
 g,f=Y;h,e=A;todo=[(0,frozenset({0}))];seen=set(todo)
 for s,S in todo:
  if s in f and not S&e:return False
  for a,T in g[s].items():
   U=frozenset(t for u in S for t in h[u].get(a,()))
   for t in T:
    p=t,U
    if p not in seen:seen.add(p);todo.append(p)
  if len(todo)>100000:return False
 return True

def main(depth,seed,pos=30,limit=200):
 R=relation();B0=all_marked(F1)
 for _ in range(depth):B0=union(B0,preimage(B0,R))
 W=[];l,r=6,0
 for i in range(pos):
  W.append(bytes([int(b) for b in fmt(l>>1).replace('-','')[::-1]])+bytes([C0])+bytes([int(b) for b in fmt(r).replace('-','')]));l,r=step(l,r)
 P=nfa(words_dfa(W));rng=random.Random(seed);start=monotonic();B=B0;N=set();A=merge(P,B,rng);print('init',len(P[0]),len(A[0]),len(B[0]),flush=True)
 for i in range(limit):
  neg=negative(A,R,B)
  if neg:
   new=neg-N;assert new;N|=new;B=union(B,words_dfa(new));assert disjoint(P,B);A=merge(P,B,rng)
  else:
   Y=post(A,R)
   if included_nfa(A,Y):
    print('SOLVED NFA',i,len(A[0]),monotonic()-start,flush=True)
    from H1142Regular import determinize
    D=determinize([0],lambda s:((a,t) for a,T in A[0][s].items() for t in T),lambda s:s in A[1]);json.dump([D[0],sorted(D[1])],open(f'h1142_nfaice_solution_{depth}_{seed}_{pos}.json','w'));return
   A=merge(join(A,Y),B,rng)
  if i%5==0:print(i,len(A[0]),len(B[0]),len(N),monotonic()-start,flush=True)
 print('LIMIT',len(A[0]),monotonic()-start,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))

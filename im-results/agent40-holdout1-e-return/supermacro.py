"""One E return, then maximal consecutive T=010U left sweep.
A checkpoint has L=1^c T with c>=1 and T starting 00 or 011.
"""
from regular import NFA,rel,compose,apply,enc,dec,ziplist
from macro import ret,prefix
from collections import defaultdict

def reverse(A):
 s,f,e=A;n=NFA();m=[n.new() for _ in e];n.eps(m[s],n.end)
 for u in f:n.eps(n.start,m[u])
 for u,row in enumerate(e):
  for v,x,y in row:n.add(m[v],m[u],x,y)
 return n.eliminate()
def sweep():
 n=NFA();s=n.start;t=n.end
 n.loop(s,[('c','c'),('d','d')]);n.loop(t,[('a','a'),('b','b')])
 n.add(s,t,'X','X');n.add(s,t,'Z','Z')
 p=n.new();q=n.new();n.path(s,p,ziplist('Xb','cd'));n.add(p,p,'b','d');n.add(p,q,'a','d')
 n.path(q,t,ziplist('ba','Xb'))
 r=n.new();n.path(q,r,ziplist('ba','cd'));n.add(r,r,'b','d');n.add(r,q,'a','d')
 return reverse(n.eliminate())
def checkpoint():
 n=NFA();s=n.start;t=n.end
 n.loop(s,[('c','c'),('d','d')]);n.loop(t,[('a','a'),('b','b')]);n.add(s,t,'Z','Z')
 p=n.new();n.path(s,p,ziplist('Xb','Xb'));n.add(p,p,'b','b')
 n.path(p,t,ziplist('aa','aa'));n.path(p,t,ziplist('abb','abb'))
 return reverse(n.eliminate())
def superrel():return compose(compose(compose(checkpoint(),rel()),sweep()),checkpoint())
def ischeck(L):
 c=len(L)-len(L.lstrip('1'));return c>0 and prefix(L[c:],3)!='010'
def superret(L,R):
 assert ischeck(L)
 L,R,n,b=ret(L,R)
 while b and not ischeck(L):
  L,R,k,b=ret(L,R);n+=k
 return L,R,n,b
def compact(A):
 s,f,e=A;rev=defaultdict(set)
 for u,row in enumerate(e):
  for v,x,y in row:rev[v].add(u)
 live=set(f);q=list(f)
 for u in q:
  for v in rev[u]:
   if v not in live:live.add(v);q.append(v)
 abc=sorted({(x,y) for u,row in enumerate(e) if u in live for v,x,y in row if v in live});index={a:i for i,a in enumerate(abc)}
 st=frozenset({s});Q=[st];ids={st:0};F=set();E=[]
 for S in Q:
  if S&f:F.add(ids[S])
  d=[set() for _ in abc]
  for u in S:
   for v,x,y in e[u]:
    if v in live:d[index[x,y]].add(v)
  row=[]
  for V in map(frozenset,d):
   if V not in ids:ids[V]=len(ids);Q.append(V)
   row.append(ids[V])
  E.append(row)
 p=[int(i in F) for i in range(len(E))]
 while True:
  mp={};v=[mp.setdefault((p[u],tuple(p[w] for w in row)),len(mp)) for u,row in enumerate(E)]
  if len(mp)==len(set(p)):p=v;break
  p=v
 dead=p[ids[frozenset()]];ee=[set() for _ in set(p)]
 for i,row in enumerate(E):
  for j,v in enumerate(row):
   if p[v]!=dead:ee[p[i]].add((p[v],*abc[j]))
 return p[0],{p[i] for i in F},ee
if __name__=='__main__':
 from itertools import product
 A=compact(superrel());print('states',len(A[2]),'edges',sum(map(len,A[2])))
 words=['']+[''.join(w)+'1' for n in range(6) for w in product('01',repeat=n)]
 k=0
 for L in words:
  if not ischeck(L):continue
  for R in words:
   expected=superret(L,R);actual={dec(x) for x in apply(A,enc(L,R))}
   assert actual=={(expected[0],expected[1],expected[3])},(L,R,expected,actual)
   k+=1
 print('matched',k)

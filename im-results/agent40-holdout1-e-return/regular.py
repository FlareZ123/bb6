"""Synchronous transducer for exact E-to-E return relation.
a,b = left 0,1; c,d = right 0,1; X=E1,Y=A1,Z=E0.
Choose enough external zero padding to contain the entire return.
"""
from collections import defaultdict
class NFA:
 def __init__(self): self.n=0;self.e=defaultdict(list);self.start=self.new();self.end=self.new()
 def new(self): n=self.n;self.n+=1;return n
 def add(self,a,b,inp,out): self.e[a].append((b,inp,out))
 def path(self,a,b,seq):
  assert seq
  for i,(x,y) in enumerate(seq):
   t=b if i==len(seq)-1 else self.new();self.add(a,t,x,y);a=t
 def eps(self,a,b):self.add(a,b,None,None)
 def loop(self,a,pairs):
  for x,y in pairs:self.add(a,a,x,y)
 def eliminate(self):
  clo=[]
  for i in range(self.n):
   v={i};q=[i]
   while q:
    for j,x,y in self.e[q.pop()]:
     if x is None and j not in v:v.add(j);q.append(j)
   clo.append(v)
  es=[set() for _ in range(self.n)]
  for i in range(self.n):
   for j in clo[i]:
    for k,x,y in self.e[j]:
     if x is not None:es[i].add((k,x,y))
  return self.start,{i for i in range(self.n) if self.end in clo[i]},es

def ziplist(a,b):assert len(a)==len(b);return list(zip(a,b))
def direct():
 n=NFA();s=n.start;t=n.end
 n.loop(s,[('a','a'),('b','b')]);n.loop(t,[('c','c'),('d','d')])
 p=n.new();n.path(s,p,ziplist('aba','bXd'));n.add(p,p,'b','d');q=n.new();n.add(p,q,'b','d');n.add(q,t,'X','c')
 p=n.new();n.path(s,p,ziplist('bbab','abbX'));n.add(p,p,'b','d');n.add(p,t,'X','c')
 return n.eliminate()
def first():
 n=NFA();s=n.start;t=n.end;n.loop(s,[('a','a'),('b','b')]);n.loop(t,[('c','c'),('d','d')]);p=n.new()
 n.path(s,p,ziplist('aab','baY'));n.add(p,p,'b','d');n.add(p,t,'X','c');return n.eliminate()
def scan():
 n=NFA();s=n.start;t=n.end;n.loop(s,[('a','a'),('b','b')]);n.loop(t,[('c','c'),('d','d')])
 p=n.new()
 for a,one in [(s,'Y'),(p,'d')]:
  n.path(a,p,ziplist(one+'cd','aba'))
  n.path(a,p,ziplist(one+'dcd','baba'))
  for w,v in [('dd','bbX'),('ccd','abbX'),('ccc','abbZ'),('dccd','babbX'),('dccc','babbZ')]:n.path(a,t,ziplist(one+w,v))
  n.path(a,t,ziplist(one+'cdcc','abbXd'))
  n.path(a,t,ziplist(one+'dcdcc','babbXd'))
  n.path(a,t,ziplist(one+'cdcd','bXddd'))
  n.path(a,t,ziplist(one+'dcdcd','bbXddd'))
 return n.eliminate()
def compose(a,b):
 sa,fa,ea=a;sb,fb,eb=b;ids={(sa,sb):0};es=[];end=set();q=[(sa,sb)]
 for u,v in q:
  i=ids[u,v];es.append(set())
  if u in fa and v in fb:end.add(i)
  for u2,x,y in ea[u]:
   for v2,y2,z in eb[v]:
    if y!=y2:continue
    w=u2,v2
    if w not in ids:ids[w]=len(ids);q.append(w)
    es[i].add((ids[w],x,z))
 return 0,end,es
def union(a,b):
 sa,fa,ea=a;sb,fb,eb=b;off=len(ea);s=off+len(eb)
 es=ea+[{(i+off,x,y) for i,x,y in e} for e in eb];es.append(es[sa]|es[sb+off]);end=fa|{i+off for i in fb}
 if sa in fa or sb in fb:end.add(s)
 return s,end,es
def rel():return union(direct(),compose(first(),scan()))
def apply(A,w):
 s,f,e=A;states={(s,'')}
 for x in w:states={(t,o+y) for u,o in states for t,i,y in e[u] if i==x}
 return {o for u,o in states if u in f}
def enc(L,R,b='X',pad=5):return 'a'*pad+L[::-1].translate(str.maketrans('01','ab'))+b+R.translate(str.maketrans('01','cd'))+'c'*pad
def dec(w):
 i=w.find('X');b=1
 if i<0:i=w.find('Z');b=0
 assert i>=0,w
 return w[:i][::-1].translate(str.maketrans('ab','01')).rstrip('0'),w[i+1:].translate(str.maketrans('cd','01')).rstrip('0'),b
if __name__=='__main__':
 from macro import ret
 from itertools import product
 A=rel();print('states',len(A[2]),'edges',sum(map(len,A[2])))
 words=['']+[''.join(w)+'1' for n in range(6) for w in product('01',repeat=n)]
 k=0
 for L in words:
  if not L.startswith('1'):continue
  for R in words:
   expected=ret(L,R);actual={dec(x) for x in apply(A,enc(L,R))}
   assert actual=={(expected[0],expected[1],expected[3])},(L,R,expected,actual)
   k+=1
 print('matched',k)

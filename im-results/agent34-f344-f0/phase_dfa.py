"""Stack abstractions recording forbidden word residues relative to the head."""
from collections import defaultdict
from itertools import product
import sys
import run42
original=run42.stack_dfa

def phase_dfa(kind,params):
 if kind!='phase':return original(kind,params)
 p,k,*words=params
 assert p>0 and k>=max(len(w)-1 for w in words)
 # state: low k bits (head-nearest first), residues of occurrence for each word
 # words are nonzero (at least one '1'), so implicit zero padding contributes none at infinity.
 mask=(1<<p)-1;prefixmask=(1<<k)-1
 states=[(0,(0,)*len(words))];idx={states[0]:0};tr=[[-1,-1]]
 def push(i,b):
  if tr[i][b]>=0:return tr[i][b]
  pref,seen=states[i];v=(pref<<1)|b
  marks=[]
  for w,m in zip(words,seen):
   m=((m<<1)|(m>>(p-1)))&mask
   if v&((1<<len(w))-1)==sum((c=='1')<<j for j,c in enumerate(w)):m|=1
   marks.append(m)
  s=(v&prefixmask,tuple(marks))
  if s not in idx:idx[s]=len(states);states.append(s);tr.append([-1,-1])
  tr[i][b]=idx[s];return tr[i][b]
 return push,tr
run42.stack_dfa=phase_dfa

def search(t,cap=30000):
 # Phase constraints usually needed only on one side. Try both then asymmetric small stack summaries.
 lefts=[]
 for p,words in [(3,('1',)),(2,('11',)),(3,('1','11')),(2,('11','1')),(3,('11',)),(2,('1',)),(4,('11',)),(4,('1',))]:
  for k in range(max(len(w)-1 for w in words),5):lefts.append(('phase',(p,k,*words)))
 rights=[('run',(1,1,1,1,1)),('run',(2,1,1,1,1)),('run',(2,2,2,1,1)),('run',(3,1,1,1,1)),('block',(1,2,1,1,0)),('block',(2,2,1,1,0)),('block',(1,3,1,1,0))]
 for l in lefts:
  for r in [l]+rights:
   try:d,n,e,s=run42.discover(t,*l,cap,right=r)
   except ValueError:continue
   return l,r,n
 return None
if __name__=='__main__':
 import json
 for line in sys.stdin:
  i,t=line.split();r=search(t)
  print(i,json.dumps(r),flush=True)

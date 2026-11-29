"""F126 arithmetic section simulator, with a separate literal zipper check.
Rule atoms are in F126SweepTransducer.lean; full Section.sound is a separate theorem.
A returned None is outside this rule system, not necessarily a halting decision.
"""
from collections import deque
from hashlib import sha256
from random import Random
import argparse,json,sys
sys.set_int_max_str_digits(0)
M='1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA'
ROW=[None if m=='---' else (int(m[0]),m[1]=='R',ord(m[2])-65) for m in [M.replace('_','')[i:i+3] for i in range(0,36,3)]]
def step(c):
 q,l,r=c; mv=ROW[2*q+(l[0] if l else 0)]
 if mv is None:return None
 b,d,q=mv
 return (q,(r[0] if r else 0,b)+l[1:],r[1:]) if d else (q,l[1:],(b,)+r)
def tape(w):return tuple(b for i,n in enumerate(w) for b in [1-i%2]*n)
def literal_section(w):
 c=(0,(0,)+tape(w),()); t=0
 while True:
  c=step(c);t+=1
  if c is None:return None
  q,l,r=c
  if q==0 and not r and l and l[0]==0:return t,l[1:]
def section(w,batch=False):
 y,*left=w
 if y<3:return None
 # Exact closed-form composition of successive even-gap drains.
 if batch and y%2==0 and left and left[0]>=4:
  g,x,*rest=left;k,h=divmod(g,4);new=y+6*k
  return k*(5*y+8)+15*k*(k-1),([new,h,x]+rest if h else [new+x]+rest)
 mode=y%2;R=deque([y if mode else y-1]);t=4*y-(4 if mode else 7)
 while True:
  if not left:g=None
  else:g,x,*rest=left
  if g is None or g>=4:
   base=5 if mode else 6
   if g is None:out=[base]
   elif g==4:out=[base+x]+rest
   else:out=[base,g-4,x]+rest
   if mode:phase=1;t+=8
   else:phase=0;R[0]+=1;t+=14
   break
  if mode and g==1:
   if x<2:return None
   out=[3,1,x-1]+rest;phase=0;t+=8;break
  need=({1:3,2:4,3:2} if not mode else {2:4,3:2})[g]
  if x<need:return None
  k,odd=divmod(x-need,2);old=mode;mode=1-odd
  base=({1:4,2:3,3:2} if not old else {2:5,3:4})[g]
  cost=({1:8,2:10,3:7} if not old else {2:8,3:5})[g]
  R.extendleft(reversed([base+2*k]+([2] if not old and g!=1 else [])))
  t+=cost+8*k+odd;left=rest
 while R:
  n=R.popleft()
  if phase==0:out[0]+=n;t+=n+1;phase=1
  else:
   if n<2:return None
   out[0]+=1
   if n==2:out[0]+=3
   else:out=[3,n-2]+out
   t+=n+5;phase=0
 return t+(1 if phase==0 else 0),out

def check(samples):
 rng=Random(4);good=0
 for _ in range(samples):
  w=[rng.randrange(3,30)]
  for _ in range(rng.randrange(1,8)):w.extend([rng.randrange(1,12),rng.randrange(4,20)])
  ans=section(w)
  if ans is None:continue
  t,out=ans;assert literal_section(w)==(t,tape(out)),(w,ans,literal_section(w))
  good+=1
 c=(0,(),())
 for _ in range(40):c=step(c)
 assert c==(0,(0,)+tape([3,2,6]),())
 return good
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--sections',type=int,default=10000);p.add_argument('--check',type=int,default=1000);a=p.parse_args()
 print('literal cross-checks:',check(a.check),flush=True)
 w=[3,2,6];clock=40;maxruns=3
 for i in range(a.sections):
  ans=section(w,True)
  if ans is None:print('outside rule system at',i);break
  t,w=ans;clock+=t;maxruns=max(maxruns,len(w))
 else:
  s=str(clock);payload=json.dumps([clock,w],separators=(',',':')).encode()
  print(json.dumps(dict(batched_sections=a.sections,clock_digits=len(s),clock_prefix=s[:20],clock_sha256=sha256(s.encode()).hexdigest(),configuration_sha256=sha256(payload).hexdigest(),max_runs=maxruns,final_runs=len(w)),indent=2))

"""Exact D-section integer recurrence, reflected H023, little-endian stacks.
Counts include failed query for halt, exclude that query for successful moves.
"""
from functools import lru_cache
@lru_cache(maxsize=256)
def rep01(k):return ((1<<(2*k))-1)//3
@lru_cache(maxsize=256)
def rep10(k):return 2*rep01(k)
def v2(x):return (x&-x).bit_length()-1
# Number of low-order pairs matching 01 (numerical value 2) or 10 (value 1).
def pairs(x,b):
 k=(x.bit_length()+2)//2+1
 d=x^(rep01(k)*b)
 return v2(d)//2

def step(l,a,r):
 if not a:
  if r&1:
   # maximal 10-prefix, plus final 11 when appropriate
   k=pairs(r,1)
   if k:
    l=(l<<(2*k))|rep10(k);r>>=2*k
    return l,0,r,2*k
   return (l<<2)|2,(r>>1)&1,r>>2,2
  # D0 E0 A1; maximal 01-prefix on the left.
  k=pairs(l,2);l>>=2*k
  r=(r>>1)<<(2*k+2)|((1<<(2*k+2))-1)
  if l&1:return (l>>1)<<1,r&1,r>>1,4+2*k
  if l&4:return None,6+2*k
  b=(l>>3)&1;d=(l>>4)&1
  return l>>5,d,(r<<4)|12|(1-b),7+2*k
 if r&1:
  k=pairs(l,2)
  if k:return l>>(2*k),1,(r<<(2*k))|rep01(k),4*k
  return l>>2,(l>>1)&1,(r<<2)|(1-(l&1)),4
 # D1 with right 0: cross maximal consecutive 1 run after this 0, plus 1.
 k=v2((r>>1)+1)+1
 return l<<k,1,(r>>k)^1,3*k

def seed():return 0,0,5,3

def check():
 import random
 t=[6,18,8,24,14,12,19,21,2,13,11,6]
 def primitive(l,a,r,n):
  q=3
  for _ in range(n):
   v=t[2*q+a]
   if v==24:return None,_+1
   b=v>>1&1;q=v>>2
   if v&1:l,a,r=(l<<1)|b,r&1,r>>1
   else:l,a,r=l>>1,l&1,(r<<1)|b
  return l,a,r,q
 for _ in range(100000):
  l=random.randrange(1<<32);r=random.randrange(1<<32);a=random.randrange(2)
  o=step(l,a,r)
  got=primitive(l,a,r,o[-1])
  if len(o)==2:assert got==o,(l,a,r,o,got)
  else:assert got==o[:3]+(3,),(l,a,r,o,got)
 print('100000 primitive comparisons passed')
if __name__=='__main__':
 import sys,time
 if '--check' in sys.argv:check();sys.exit()
 l,a,r,n=seed();start=time.monotonic();roots=0
 for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 1000000):
  o=step(l,a,r)
  if len(o)==2:print('HALT',i,n+o[-1]);break
  l,a,r,k=o;n+=k
  if not l and not a:roots+=1
  if i%100000==0:print(i,'primitive',n,'bits',l.bit_length()+r.bit_length()+1,'roots',roots,'time',round(time.monotonic()-start,2),flush=True)

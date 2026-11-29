from collections import Counter
from pathlib import Path
import sys

def parse(s):return [-1 if a=='---' else 12*int(a[0])+6*(a[1]=='R')+ord(a[2])-65 for a in (s[i:i+3] for i in range(0,36,3))]
def canon(p):return min(p[i:]+p[:i] for i in range(len(p)))
def motifs(w):
 C=Counter()
 for k in range(1,13):
  if len(w)<3*k:break
  j=0
  while j+3*k<=len(w):
   p=w[j:j+k]
   if w[j+k:j+2*k]!=p or w[j+2*k:j+3*k]!=p:j+=1;continue
   if any(k%l==0 and p==p[:l]*(k//l) for l in range(1,k)):j+=k;continue
   n=3
   while w[j+n*k:j+(n+1)*k]==p:n+=1
   C[canon(p)]+=n*k;j+=n*k
 return C

def mine(t):
 p=parse(t);q=l=r=0;cs=[Counter(),Counter()]
 for n in range(200001):
  a=p[2*q+(l&1)]
  if a<0:return None,(n,2*q+(l&1))
  if n%4000==3999 or n in (999,9999,19999,49999):
   for d,w in enumerate([bin(l>>1)[2:][::-1],bin(r)[2:][::-1]]):cs[d].update(motifs(w))
  w=a//12;q=a%6
  if a%12>=6:l=((l>>1)<<2)|(w<<1)|(r&1);r>>=1
  else:l>>=1;r=(r<<1)|w
 return [' '.join([t,*[','.join(p for p,n in c.most_common(3)) or '0' for c in cs]])],None

if __name__=='__main__':
 with open(sys.argv[2],'w') as out,open(sys.argv[3],'w') as late:
  for t in Path(sys.argv[1]).read_text().splitlines():
   data,hole=mine(t)
   if hole:
    assert t.count('---')==1
    late.write(f'{t} {hole[0]} {hole[1]}\n')
   else:out.write(data[0]+'\n')

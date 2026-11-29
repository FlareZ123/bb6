"""Exact pending-run valuation records during batched authentic simulation."""
from batched import rule, mul_z
from functools import lru_cache
from time import perf_counter
import argparse

@lru_cache(maxsize=200000)
def leaf_low(P,s,n):
    E=0; phases=0
    for j in range(n):
        p=1-(P&1);q=rule(s,p)
        if q is None:return P,s,E,j,phases
        s,e,C,m,_=q
        N=P if p else (P^(P<<1))^1
        P=mul_z(N>>1,m)^C;E+=e;phases|=p<<j
    return P,s,E,n,phases

@lru_cache(maxsize=None)
def stats(j,phase):
    word=format(phase,f'0{j}b')[::-1] if j else ''
    runs=word.split('0')
    return len(runs[0]),len(runs[-1]),max(map(len,runs)),word.count('0')

class Tracker:
    def __init__(self):self.N=self.streak=self.maximum=self.clean=0;self.records=[]
    def add(self,j,phase):
        pre,suf,mx,clean=stats(j,phase)
        m=max(mx,self.streak+pre)
        if m>self.maximum:
            self.maximum=m
            self.records.append((self.N,j,phase,m))
        self.streak=suf if clean else self.streak+j
        self.N+=j;self.clean+=clean

    def batch(self,P,s,n):
        if n<=8:
            low,high=P&((1<<n)-1),P>>n
            a,t,E,j,phase=leaf_low(low,s,n)
            self.add(j,phase)
            return a^(mul_z(high,E)<<(n-j)),t,E,j
        k=n//2;low=P&((1<<k)-1);high=P>>k
        a,t,E,j=self.batch(low,s,k)
        a^=mul_z(high,E)<<(k-j)
        if j<k:return a,t,E,j
        b,u,F,l=self.batch(a,t,n-k)
        return b,u,E+F,k+l

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--n',type=int,default=125000000);ap.add_argument('--chunk',type=int,default=8388608);a=ap.parse_args()
    P,s,E=1,'',0;t=Tracker();start=perf_counter()
    while t.N<a.n:
        n=min(a.chunk,a.n-t.N);P,s,e,j=t.batch(P,s,n);E+=e
        print('returns',t.N,'clean',t.clean,'max_pending',t.maximum,'current_pending',t.streak,'degree',P.bit_length()-1,'suffix',s,'E',E,'seconds',round(perf_counter()-start,2),flush=True)
        if j<n:break
    print('records (leaf offset, length, phase bits, maximum)',t.records,flush=True)

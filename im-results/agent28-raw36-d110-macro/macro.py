"""Exact A-return discovery model; the primitive replay is an independent finite test."""
from collections import Counter
TABLE = "1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF"
T = [None if x == '---' else (int(x[0]), 1 if x[1]=='R' else -1, ord(x[2])-65)
     for row in TABLE.split('_') for x in (row[:3],row[3:])]
def trailing_ones(x):
    return (x ^ (x+1)).bit_length()-1
def step(L,R):
    if R&1:
        j=trailing_ones(L); b=(L>>(j+1))&1
        return L>>(j+2), b|2|((R>>1)<<(j+3)), ('L',j),j+2
    k=trailing_ones(R>>1); c=(R>>(k+2))&1
    if c:
        return (L<<(k+3))|(1<<(k+2))|2,R>>(k+3),('R',k),k+3
    d=(R>>(k+3))&1
    if not d:
        return ((L<<k)|(1<<(k-1))) if k else L,((R>>(k+4))<<4)|10|int(k==0),('D0',k),k+10
    e=(R>>(k+4))&1
    if e: raise RuntimeError(('E1 query',L,R,k+4))
    f=(R>>(k+5))&1
    return (L<<(k+2))|(1<<(k+1))|1,((R>>(k+6))<<4)|2|((1-f)<<3),('D1',k),k+8
def test(N):
    L=R=0; a=set(); h=q=t=0
    for i in range(N):
        ll,rr,typ,cost=step(L,R)
        for n in range(cost):
            w,d,q=T[2*q+(h in a)]
            if w:a.add(h)
            else:a.discard(h)
            h+=d;t+=1
        assert q==0
        x=sum(1<<(h-1-p) for p in a if p<h)
        y=sum(1<<(p-h) for p in a if p>=h)
        assert (ll,rr)==(x,y),(i,typ,cost,L,R,ll,rr,x,y)
        L,R=ll,rr
    print('verified',N,t)
def scan(N):
    L=R=t=0; counts=Counter()
    for _ in range(N):
        L,R,typ,cost=step(L,R); counts[typ]+=1; t+=cost
    print('returns',N,'primitive steps',t,'types',counts)
if __name__=='__main__':
    import sys
    test(10000); scan(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)

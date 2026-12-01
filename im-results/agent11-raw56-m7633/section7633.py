"""Exact B0-to-B0 run map for Raw56/E10LB M7633.

L=(a,b,...) represents left bits 1^a 0 1^b 0 ... nearest first,
with a>=0, later lengths positive, and (0,) blank.
R=((z,y),...) represents right bits INCLUDING the scanned zero,
0^z 1^y ..., all z,y positive, empty R all blank.
Return (L',R',positive primitive cost), or None for F0 at +2.
"""
import random
from collections import Counter

def canon(L):
    return L if L else (0,)

def addzeros(R,k):
    if not R:
        return ()
    z,y=R[0]
    return ((z+k,y),)+R[1:]

def triple(R):
    if not R:
        return 3,()
    z,y=R[0]
    if z==3:
        return 3+y,R[1:]
    return 3,((z-3,y),)+R[1:]

def Afinish(k,L,R,cost):
    # State A at the first one of 1^k. L beyond its preceding zero.
    cost+=k+1
    base=() if L==(0,) else L
    if not R:
        return (k+1,)+base,(),cost
    z,y=R[0]
    T=R[1:]
    if z>=2:
        return (k+1,)+base,((z-1,y),)+T,cost
    n=k+2
    cost+=n
    R2=(((1,y-1),)+T) if y>1 else addzeros(T,1)
    if n%2==0:
        return canon(L),addzeros(R2,n),cost
    return (1,)+base,addzeros(R2,n-2),cost+2

def macro(L,R):
    a=L[0]
    S=L[1:]
    z,y=R[0] if R else (float('inf'),0)
    T=R[1:] if R else ()
    if z==1:
        if y==1:
            return None
        if y==2:
            return (0,a+2)+S,T,3
        if y==3:
            return (1,a+2)+S,T,6
        if y==4:
            return (a+2,)+S,addzeros(T,3),8
        return (a+2,)+S,((3,y-4),)+T,8
    if z==2:
        return Afinish(y,(a+1,)+S,T,4)
    k,T2=triple(R)
    if a==0:
        return Afinish(k,canon(S),T2,6)
    if a%2:
        return canon(S),((a+1,k),)+T2,5+a
    return (1,)+S,((a-1,k),)+T2,7+a

# Independent primitive simulator; no use of run-map formulas.
M='1RB1RA_1RC0LE_0RD1RF_1LD1LE_0RA0LB_---0RB'.replace('_','')
D=[M[i:i+3] for i in range(0,len(M),3)]
def dec(L,R):
    l='0'.join('1'*a for a in L)
    r=''.join('0'*z+'1'*y for z,y in R)
    return {i:1 for i,c in [*enumerate(r),*((-i-1,c) for i,c in enumerate(l))] if c=='1'}

def run(L,R):
    t=dec(L,R);q=1;x=0;n=0
    while True:
        a=t.get(x,0);d=D[q*2+a]
        if d=='---':
            return None,(n,q,x)
        if d[0]=='1':
            t[x]=1
        else:
            t.pop(x,None)
        x+=1 if d[1]=='R' else -1
        q=ord(d[2])-65
        n+=1
        if q==1 and not t.get(x,0):
            return (frozenset(i-x for i in t),n),None
        assert n<10000

def check(L,R):
    m=macro(L,R);r,fail=run(L,R)
    if m is None:
        assert r is None and fail[0]==2 and fail[1]==5,(L,R,m,r,fail)
    else:
        L2,R2,n=m
        assert r==(frozenset(dec(L2,R2)),n),(L,R,m,r)

def selftest():
    rng=random.Random(7633)
    n=0
    for a in range(25):
        for b in [(),(1,),(3,2)]:
            for z in range(1,20):
                for y in range(1,16):
                    for R in [(),((1,1),),((2,3),),((3,1),(1,5))]:
                        check((a,)+b,((z,y),)+R);n+=1
            check((a,)+b,());n+=1
    for _ in range(20000):
        L=(rng.randrange(100),)+tuple(rng.randrange(1,100) for _ in range(rng.randrange(8)))
        R=tuple((rng.randrange(1,100),rng.randrange(1,100)) for _ in range(rng.randrange(8)))
        check(L,R);n+=1
    print('checked',n)

def orbit(limit):
    L=(1,);R=();n=1
    ys=Counter();ls=Counter();zs=Counter();s=Counter()
    for i in range(limit):
        ls[L[0]]+=1
        if R:
            z,y=R[0];ys[y]+=1;zs[z]+=1
            if y==1:
                s[(L[0],z,R[1] if len(R)>1 else None)]+=1
        m=macro(L,R)
        if m is None:
            print('F0',i,n+2,L[:20],R[:20]);return
        L,R,d=m;n+=d
    print('survived',limit,'sections, primitive steps',n)
    print('front y counts',ys,'max z',max(zs,default=0),'max a',max(ls,default=0))
    print('front singleton cases',s)

if __name__=='__main__':
    import sys
    selftest()
    if len(sys.argv)>1:
        orbit(int(sys.argv[1]))

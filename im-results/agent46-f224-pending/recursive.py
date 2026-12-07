"""Recursive exact F224 macro evaluator. See FourSweep.md."""
from affine_cycles import scan,pack,push_tile,push_lit
from collections import defaultdict
import argparse,random

def cat(*chunks):
    out=[]
    for ch in chunks:
        for t,n in ch:
            if t<0:push_tile(out,t,n)
            else:push_lit(out,t)
    return tuple(out)
def AA(n):return ((-3,n),) if n else ()
def BB(n):return ((-4,n),) if n else ()
def L(*a):return pack(a)
def splitprefix(s):
    k=0
    while k<len(s) and s[k][0]<0:k+=1
    return s[:k],s[k:]
def count_type(s,t):return s[0][1] if s and s[0][0]==t else 0
def stats0():return defaultdict(int)
def multi(s,k,p=0):
    c=0
    for _ in range(k):
        q=scan(s,p=p)
        if q is None:return None
        s,cc=q;c+=cc
    return s,c
def iterT(s,k,st=None,depth=0):
    if st is None:st=stats0()
    st['depth']=max(st['depth'],depth)
    pre=[];q=0;cost=0
    while k:
        P,s=splitprefix(s)
        for t,n in P:push_tile(pre,t,n);q+=n
        if s==L(3):
            c=17*k+8*k*(k-1)+16*q*k
            push_tile(pre,-4,k);cost+=c;st['T3']+=k
            return tuple(pre)+s,cost
        if s in ((),L(3,3)):
            if s==L(3,3):
                s,c=scan(s,p=3);cost+=c+16*q;k-=1;st['directT']+=1
                continue
            j=k//2
            if j:
                cost+=j*(32+32*q)+32*j*(j-1)
                push_tile(pre,-3,2*j);q+=2*j;k-=2*j;st['Tnil']+=2*j
                continue
        if len(s)>=2 and s[0][0]==3 and s[1][0]==-3 and s[1][1]>=2 and k>=4:
            n=s[1][1];j=min(n//2,k//4)
            r=iterT(s[2:],j,st,depth+1)
            if r is None:return None
            u,c=r
            cost+=j*(16*n+161)+112*j*(j-1)+c+64*q*j
            s=cat(AA(4*j),L(3),AA(n-2*j),u);k-=4*j;st['T4']+=4*j
            continue
        r=scan(s,p=3);st['directT']+=1
        if r is None:return None
        s,c=r;cost+=c+16*q;k-=1
    return cat(tuple(pre),s),cost
def parse_Z_A_3_A(s):
    if len(s)<4 or s[0][0]!=0 or s[1][0]!=1:return None
    i=2;m=0
    if s[i][0]==-3:m=s[i][1];i+=1
    if i+1<len(s) and s[i][0]==3 and s[i+1][0]==-3 and s[i+1][1]>=2:return m,s[i+1][1],s[i+2:]
    return None
def iterS(s,k,st=None,work=10**9):
    if st is None:st=stats0()
    cost=0;done=0
    while k and st['directS']+st['directT']<work:
        m=count_type(s,-3)
        if m and k>=2:
            j=min(m,k//2);r=iterT(s[1:],2*j,st)
            if r is None:return None,done,cost
            u,c=r;s=cat(AA(m-j),u)
            cost+=32*m*j-16*j*j+8*j+c;k-=2*j;done+=2*j;st['S2']+=2*j;continue
        v=parse_Z_A_3_A(s)
        if v and k>=4:
            m,n,V=v;j=min(n//2,k//4);r=iterT(V,j,st)
            if r is None:return None,done,cost
            u,c=r;s=cat(L(0,1),AA(m+2*j),L(3),AA(n-2*j),u)
            cost+=j*(64*m+16*n+145)+48*j*(j-1)+c;k-=4*j;done+=4*j;st['S4']+=4*j;continue
        r=scan(s);st['directS']+=1
        if r is None:return None,done,cost
        s,c=r;cost+=c;k-=1;done+=1
    return s,done,cost

def tests():
    from itertools import product
    count=0
    for m in range(6):
        for n in range(2,7):
            for V in product(range(5),repeat=4):
                q=scan(pack(V),p=3)
                x=multi(cat(L(0,1),AA(m),L(3),AA(n),pack(V)),4)
                y=multi(cat(AA(m),L(3),AA(n),pack(V)),4,3)
                if q is None:assert x is None and y is None
                else:
                    u,c=q
                    assert x==(cat(L(0,1),AA(m+2),L(3),AA(n-2),u),64*m+16*n+145+c)
                    assert y==(cat(AA(m+4),L(3),AA(n-2),u),64*m+16*n+161+c)
                count+=1
    rng=random.Random(16)
    for i in range(5000):
        a=pack(tuple(rng.randrange(5) for j in range(rng.randrange(10))))
        if i%3==0:a=cat(L(0,1),AA(rng.randrange(1,8)),L(3),AA(rng.randrange(1,8)),a)
        if i%3==1:a=cat(AA(rng.randrange(1,8)),L(3),AA(rng.randrange(1,8)),a)
        k=rng.randrange(40)
        assert multi(a,k,3)==iterT(a,k)
        v=multi(a,k);r=iterS(a,k)
        assert (v is None and r[0] is None) or (v==(r[0],r[2]) and r[1]==k)
    print(dict(four_sweep_tests_each=count,random_tests=5000))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--tests",action="store_true");p.add_argument("--sweeps",type=int,default=10**6);p.add_argument("--work",type=int,default=100000)
    a=p.parse_args()
    if a.tests:tests()
    else:
        st=stats0();s,k,c=iterS(L(3),a.sweeps,st,a.work)
        print(dict(completed=k,clock_of_completed=9+c,chunks=len(s) if s is not None else None,stats=dict(st)))

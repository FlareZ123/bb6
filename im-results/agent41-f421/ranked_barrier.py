"""Exact rank-budgeted local recovery for F421. Run with Python 3.

Rows are far-to-near (p,q,marked). Integer arithmetic is unbounded.
The executable uses the existing saturated-carry and odd-crossing equations.
It does not decide the authentic blank orbit.
"""
from dataclasses import dataclass
from random import Random

P,Q,Z,E="10","01","00","011"

@dataclass(frozen=True)
class Row:
    p:int
    q:int
    mark:bool=True

def rowsword(rows):
    return "".join(P*r.p+Z*int(r.mark)+Q*r.q for r in reversed(rows))

def frame(a,b,rows,tail=""):
    return P*a+Q*b+rowsword(rows)+tail

def capacity(rows):
    h=0
    for r in rows:
        e=int(r.mark)
        k=min(2*h+e,h+(r.p+e)//2)
        if (r.p+e)%2: k=min(k,r.p)
        if not r.mark and r.p>0 and r.q<2:k=0
        if r.mark and r.p>1 and r.q==0:k=min(k,1)
        h=k
    return h

def block(a,b,rows,k):
    assert 0<=k<=capacity(rows)
    h=k; out=[]
    cost=k*(8*a+8*b+16)+12*k*(k-1)
    for r in reversed(rows):
        e=int(r.mark);v=min(h,r.p);hits=(v+e)//2
        bor=v-hits; nxt=h-hits
        cost+=4*(v*r.p-v*(v-1)//2)+8*(nxt*r.q+bor*(bor-1)//2+e*bor+(h-v)*hits)
        out.append(Row(r.p-v,r.q+hits,bool((v+e)%2)))
        h=nxt
    assert h==0
    return a+2*k,b+k,list(reversed(out)),cost

def normalize(b,rows):
    # clear zero-P ghosts merge toward the nearer row, or the leader.
    out=[]
    for r in reversed(rows):
        if r.p==0 and not r.mark:
            if out:
                z=out[-1];out[-1]=Row(z.p,z.q+r.q,z.mark)
            else:b+=r.q
        else:out.append(r)
    return b,list(reversed(out))

def crossed(b,clear):
    # Odd D across a clear near prefix, with its terminal P^x E.
    # clear far-to-near; J_i has the next nearer Q as P.
    x=clear[0].q if clear else b
    J=[Row(clear[i+1].q if i+1<len(clear) else b,r.p-1)
       for i,r in enumerate(clear)]
    return x,J

def segcost(rows):
    return sum(4*r.p+8*r.q+4 for r in rows)

def recover(a,b,rows):
    """If the maximal block meets a zero-marked barrier, return the exact
    two-crossing endpoint. O(n) arithmetic ops, output carries are integers.
    For the other endpoint return the maximal block, ready for the suffix.
    Tail represented as (kind, separator lengths, remaining rows), not expanded.
    """
    n=len(rows)
    assert a>=1 and b>=2 and all(r.mark and r.p>=0 and
        (r.q>=1<<i or i==0 and r.q==0 and r.p>0) for i,r in enumerate(rows))
    # If a zero is present at the beginning, its incoming count may be 0.
    # This additional leader condition is only needed in that case.
    assert all(r.p>0 for r in rows) or b>=2**n+1
    k=capacity(rows); A,D,S,cost=block(a,b,rows,k)
    D,S=normalize(D,S)
    js=[i for i,r in enumerate(S) if r.mark]
    if not js:
        return dict(kind="clear",a=A,b=D,rows=S,cost=cost,k=k)
    j=js[-1];bar=S[j];C=S[j+1:];F=S[:j]
    assert bar.p==0 and bar.q>=1 and all(r.p>0 and not r.mark and r.q>=2 for r in C)
    x,J=crossed(D,C);m=len(J)
    assert x>=3 and all(r.p>=4*2**i+1 and r.q>=0 for i,r in enumerate(J))
    cost+=8*A+segcost(J)+4*x+13
    # Strong P implies no second zero-P obstruction. The nearest Q=0
    # determines the first short-Q boundary, including the farthest row.
    zeros=[i for i,r in enumerate(J) if r.q==0]
    z=max(zeros) if zeros else None
    h=2**(m-(z if z is not None else 0))-1
    assert h==capacity(J)
    A2,D2,T,c2=block(1,A+1,J,h);cost+=c2
    assert all(r.p>=2*2**i+2 for i,r in enumerate(T))
    if z is None:
        assert all(not r.mark and r.q>=2 for r in T)
        L=[Row(T[0].q if T else D2,x-1)]
        L += [Row(T[i+1].q if i+1<m else D2,r.p-1) for i,r in enumerate(T)]
        kind="full"
        tail=(bar.q-1,F)
    else:
        assert T[z].q==1 and not T[z].mark
        assert all(not r.mark and r.q>=2 for r in T[z+1:])
        L=[Row(T[i+1].q if i+1<m else D2,T[i].p-1) for i in range(z,m)]
        kind="short"
        # E consumes first bit of next positive P. If z=0, the
        # next P is the terminal P^x of the earlier D crossing.
        tail=(T[:z],x,bar.q-1,F)
    cost+=8*A2+segcost(L)+13
    assert all(r.mark and r.p>=1 and r.q>=2**i+1 for i,r in enumerate(L))
    assert A2+1>=2**len(L)
    return dict(kind=kind,a=1,b=A2+1,rows=L,tail=tail,cost=cost,
                k=k,h=h,barrier_rank=j,old_width=n,crossed_width=m,short_rank=z)

def endpoint(out,U=""):
    if out["kind"]=="clear":return frame(out["a"],out["b"],out["rows"],U)
    if out["kind"]=="full":
        r,F=out["tail"];suffix=P+Q*r+rowsword(F)+U
    else:
        T,x,r,F=out["tail"]
        if T:
            last=T[-1]
            assert last.p>=2
            suffix=P+"0"+P*(last.p-1)+Z*int(last.mark)+Q*last.q+rowsword(T[:-1])+P*x+E+Q*r+rowsword(F)+U
        else:
            suffix=P+"0"+P*(x-1)+E+Q*r+rowsword(F)+U
    return frame(out["a"],out["b"],out["rows"],suffix)

def primitive_check(u,v,steps):
    table=[[(1,1,1),(0,-1,2)],[(1,1,2),(0,1,2)],
        [(1,-1,3),(0,1,1)],[(1,-1,0),(0,-1,4)],
        [(1,-1,3),(1,-1,5)],[(1,-1,3),None]]
    ones={1}|{-i for i,b in enumerate(u) if b=="1"}
    state=3;head=0
    for _ in range(steps):
        t=table[state][int(head in ones)]
        assert t is not None,"F1 queried"
        bit,dx,state=t
        if bit:ones.add(head)
        else:ones.discard(head)
        head+=dx
    expect={head+1}|{head-i for i,b in enumerate(v) if b=="1"}
    assert state==3 and ones==expect,(u,v,steps,state,head)

def selftest(count=2000):
    rng=Random(421041);tot={"clear":0,"full":0,"short":0};checked=0;maxclock=0
    for t in range(count):
        n=rng.randrange(1,8)
        zero=t%4==0
        rows=[Row(rng.randrange(0 if zero else 1,4*2**i+1),
                    rng.randrange(2**i,4*2**i+1)) for i in range(n)]
        if t%5==0 and rows[0].p>0:rows[0]=Row(rows[0].p,0)
        a=rng.randrange(1,7);b=rng.randrange(2,15) if not zero else 2**n+rng.randrange(1,8)
        out=recover(a,b,rows)
        tot[out["kind"]]+=1
        # An arbitrary suffix deliberately includes an immediate F1 token.
        # The certified recovery must not read it.
        U="111010011"
        if out["cost"]<=500000:
            primitive_check(frame(a,b,rows,U),endpoint(out,U),out["cost"])
            checked+=1;maxclock=max(maxclock,out["cost"])
    return dict(cases=count,types=tot,primitive_checks=checked,max_checked_clock=maxclock)

if __name__=="__main__":
    print(selftest())

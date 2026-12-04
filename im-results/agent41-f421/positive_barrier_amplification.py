"""Local positive-barrier amplification. Run python3 positive_barrier_amplification.py."""
from random import Random
import ranked_barrier as rb

def recover(a,b,rows):
    assert a>=1 and b>=2 and all(r.mark and r.p>=0 and
        (r.q>=1 or i==0 and r.q==0 and r.p>0) for i,r in enumerate(rows))
    k=rb.capacity(rows); A,D,S,cost=rb.block(a,b,rows,k)
    D,S=rb.normalize(D,S)
    js=[i for i,r in enumerate(S) if r.mark]
    if not js:return dict(kind="clear",a=A,b=D,rows=S,cost=cost,k=k)
    j=js[-1];bar=S[j];C=S[j+1:];F=S[:j]
    assert bar.p==0 and bar.q>=1 and all(r.p>0 and not r.mark and r.q>=2 for r in C)
    h0=k
    for rr in reversed(rows):
        v=min(h0,rr.p);hits=(v+1)//2
        if rr.p==v and v%2==0:
            k0=v
            break
        h0-=hits
    else: raise AssertionError("zero barrier not found")
    x,J=rb.crossed(D,C);m=len(J)
    assert x>=k0+2 and all(r.p>=2*(k0+1)*2**i+1 and r.q>=0 for i,r in enumerate(J))
    cost+=8*A+rb.segcost(J)+4*x+13
    zeros=[i for i,r in enumerate(J) if r.q==0]; z=max(zeros) if zeros else None
    h=2**(m-(z if z is not None else 0))-1
    assert h==rb.capacity(J)
    A2,D2,T,c2=rb.block(1,A+1,J,h);cost+=c2
    assert all(r.p>=2*k0*2**i+2 for i,r in enumerate(T))
    if z is None:
        assert all(not r.mark and r.q>=2 for r in T)
        L=[rb.Row(T[0].q if T else D2,x-1)]
        L += [rb.Row(T[i+1].q if i+1<m else D2,r.p-1) for i,r in enumerate(T)]
        kind="full";tail=(bar.q-1,F)
    else:
        assert T[z].q==1 and not T[z].mark
        assert all(not r.mark and r.q>=2 for r in T[z+1:])
        L=[rb.Row(T[i+1].q if i+1<m else D2,T[i].p-1) for i in range(z,m)]
        kind="short";tail=(T[:z],x,bar.q-1,F)
    cost+=8*A2+rb.segcost(L)+13
    assert all(r.mark and r.p>=1 and r.q>=k0*2**i+1 for i,r in enumerate(L))
    assert A2+1>=2**len(L)
    return dict(kind=kind,a=1,b=A2+1,rows=L,tail=tail,cost=cost,k=k,h=h,
        barrier_rank=j,old_width=len(rows),crossed_width=m,short_rank=z,k0=k0)

def test():
    for positive in (True,False):
        rng=Random(421)
        for i in range(10000):
            n=rng.randrange(1,10)
            rows=[rb.Row(rng.randrange(int(positive),4*2**j+1),rng.randrange(1,8)) for j in range(n)]
            if i%2==0 and rows[0].p:rows[0]=rb.Row(rows[0].p,0)
            a=rng.randrange(1,8);b=rng.randrange(2,10)
            recover(a,b,rows)
    rng=Random(479421);tot={};checked=0;mx=0
    for i in range(1200):
        n=rng.randrange(1,8)
        rows=[rb.Row(rng.randrange(0,4*2**j+1),rng.randrange(1,8)) for j in range(n)]
        if i%2==0 and rows[0].p:rows[0]=rb.Row(rows[0].p,0)
        a=rng.randrange(1,8);b=rng.randrange(2,10)
        out=recover(a,b,rows);tot[out["kind"]]=tot.get(out["kind"],0)+1
        if out["cost"]<=200000:
            rb.primitive_check(rb.frame(a,b,rows,"111010011"),rb.endpoint(out,"111010011"),out["cost"])
            checked+=1;mx=max(mx,out["cost"])
    return dict(arithmetic=20000,cases=1200,types=tot,primitive_checks=checked,max_checked_clock=mx)

if __name__=="__main__":print(test())

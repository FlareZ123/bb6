"""Root compatibility of large odd two-gap collisions, and cycle re-entry.

All affine comparisons are exact. A protected suffix may expose its first
layer; the next layer is opaque, and must finish its complete F-budget.
"""
import argparse
import all_dimension_cycle as M
from tail_core import pop
S=M.S
ORIGINAL=M.extract

def extract(w):
    rs,t=w
    assert isinstance(t,M.Tail) and t.complete()
    a=[]
    for d,e,n in rs:
        if (d,e)==(2,2):
            a.extend([0]*int(n))
        elif (d,e)==(0,2):
            assert a and a[-1]==0
            a[-1]=n
        else: raise AssertionError(rs)
    assert len(a)>t.i
    old=list(M.BG)
    post=[old[i]-M.H//4**(i+1) for i in range(len(old))]
    delta=[]
    for i,x in enumerate(a[len(a)-t.i:] if t.i else []):
        delta.append(x-post[i]); post[i]=x
    M.flex_post=post; M.flex_delta=delta
    return a[:len(a)-t.i],t.i

def odd_even_step(xs,g):
    # Odd0 and odd2 share J(2)=B at root. Their raw terminal
    # cores differ, but that is accounted for in the suffix H.
    M.BG=g; M.clear()
    z,k,_,_=M.F(M.rawtail(xs[1:]),None)
    out=M.cat(M.B(),M.A(z,xs[0]))
    ys,_=M.extract(out)
    return ys,k+1

def odd_collision(m,phase):
    assert m in (1,3) and 0<=phase<15
    h=4**5*(1+3*S.var(0))
    y=1000*h+4**5*S.var(3)  # y=b'*h, b'>=1000
    H0=16*h; Hc=3*y+(7 if m==1 else 12)*h
    x=10**6*(H0+Hc)+S.var(1)
    g=[32*(H0+Hc)//4+100+S.var(5)]
    old=g[0]
    xs=[x]; returns=0; M.DEPTH=1
    phases=[("odd3",H0)]*phase+[
        ("odd3",Hc),("stop3",(2 if m==1 else 3)*h),
        ("odd0",2*h),("stop3",2*h),("odd2",h)]
    total=0
    for tag,H in phases:
        M.H=H; total+=H
        if tag in ("odd3","stop3"):
            xs,k,*_=M.step(xs,g)
        else:
            xs,k=odd_even_step(xs,g)
        g=M.flex_post
        returns+=k
        assert g[0]>0
    extra=2 if phase in (2,5,8) else 0
    assert g[0]==old-total//4+extra
    assert len(xs) in (3,4)
    return xs,returns,extra

def admissible(xs,h):
    m=len(xs)
    return xs[0]>=10**6*h*4**(m-1) and all(
        xs[i]>=32*h*4**(m-1-i)+100 for i in range(1,m))

def reenter(t,power,mod3,table):
    h=4**power*(1+mod3*S.var(0))
    x=10**14*h+S.var(1)
    xs=[a*x+b*h+c for a,b,c in table[t]]
    g=[10**12*h+S.var(2)]; old=g[0]
    M.DEPTH=1; M.H=h
    returns=0
    for i in range(401):
        if admissible(xs,h):
            assert g[0]>=32*h//4+100
            return i,xs,returns,g[0]-old
        xs,k,*_=M.step(xs,g)
        returns+=k; g=M.flex_post
    raise AssertionError("no re-entry in certified bound")

HIGH=[(72,4),(80,4),(132,12),(67,3),(95,6),(62,9),(42,4),
      (83,4),(79,7),(45,2),(26,2),(52,3),(48,2),(0,1),(77,3)]
FIXED={
    6:[(72,4),(52,7),(173,21),(67,3),(95,10),(93,11),(42,4),
       (83,4),(79,7),(45,2),(26,2),(52,3),(48,2),(0,1),(77,3)],
    7:[(72,4),(80,5),(161,13),(67,3),(95,5),(104,15),(42,4),
       (83,4),(34,3),(45,2),(56,3),(52,3),(48,2),(0,1),(77,3)],
    8:[(72,4),(80,4),(187,10),(67,3),(209,10),(62,9),(27,4),
       (83,4),(19,3),(45,2),(41,3),(52,3),(48,2),(0,1),(77,3)],
}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--collision",action="store_true")
    p.add_argument("--high",type=int,choices=range(9))
    p.add_argument("--fixed",type=int,choices=range(6,9))
    args=p.parse_args()
    table={t:pop(t)[0] for t in range(15)}
    M.extract=extract
    try:
        if args.collision:
            for m in (1,3):
                for phase in range(15):
                    print(m,phase,*odd_collision(m,phase),flush=True)
        if args.high is not None or args.fixed is not None:
            power=20+args.high if args.high is not None else args.fixed
            mod3=27 if args.high is not None else 0
            want=HIGH if args.high is not None else FIXED[power]
            for t in range(15):
                i,xs,k,delta=reenter(t,power,mod3,table)
                assert (i,len(xs))==want[t]
                print(t,i,xs,k,delta,flush=True)
    finally:
        M.extract=ORIGINAL

if __name__=="__main__": main()

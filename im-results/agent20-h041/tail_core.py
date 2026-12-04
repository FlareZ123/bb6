"""Unbounded-dimension terminal-tail certificates for H041.

Uses the exact symbolic F/G calculus in all_dimension_cycle.py.
Only the finite terminal-core transitions are evaluated explicitly.
No numerical sampling of the dimension or interior gaps is used.
"""
import all_dimension_cycle as M
S=M.S

def raw_core(w):
    # w is a stripped normal suffix ending in odd0/2/3 or stop3.
    tag="odd"+str(w[-1]) if len(w)%2 else "stop"+str(w[-1])
    v=tuple(x for a in w[:len(w)//2*2:2] for x in ([0]*(1+a//2)+[2]))
    if tag in ("odd3","odd2"): return tag,v+(0,0,3)
    if tag=="stop3": return tag,v+(0,)
    if tag=="odd0": return tag,v+(0,3)
    raise ValueError(tag)

def literal_normal(w):
    c=0
    while True:
        i=0
        while i+1<len(w) and w[i] in (0,2) and w[i+1]==2: i+=2
        if i+1>=len(w) or w[i] not in (0,2) or w[i+1]!=0: break
        w=tuple(x for a in w[:i+2:2] for x in ([0]*(1+a//2)+[2]))+w[i+2:]
        c+=1
    p=0
    while w[:2]==(0,2): p+=1; w=w[2:]
    return w,c,p

def odd_even_step(xs,old):
    # Odd2 has J(2)=B at root instead of K(2)=P.
    M.BG=[old]; M.clear()
    z,k,_,_=M.F(M.rawtail(xs[1:]),None)
    out=M.cat(M.B(),M.A(z,xs[0]))
    ys,depth=M.extract(out)
    return ys,k+1

def pop(b,power=6):
    """Fixed residual b; arbitrary r>=power+2 with >=2 middle layers.
    h=4^(r-2), x>=4*10^6*h, first middle gap >=(4b+40)h/4+100.
    All remaining middle gaps obey the corresponding scaled bound.
    """
    assert 0<=b<=14
    h=4**power*(1+3*S.var(0))
    x=4*10**6*h+S.var(1)
    g=(4*b+40)*h//4+100+S.var(2)
    M.DEPTH=1
    xs=[x]; returns=0; loss=0
    u=(2,2)+(0,2)*b+(3,)
    tags=[]
    for _ in range(b+3):
        tag,v=raw_core(u); tags.append(tag)
        u,c,p=literal_normal(v)
        assert c%2==1 and p==(c+1)//2
        M.H=(c+1)//2*h
        old=g-loss*h//4
        if tag in ("odd3","stop3"):
            xs,k,*_=M.step(xs,[old])
        elif tag=="odd2":
            xs,k=odd_even_step(xs,old)
        else: raise AssertionError(tag)
        loss+=c+1-p; returns+=k
    assert tags==["odd3"]*(b+1)+["stop3","odd2"]
    assert u==(3,) and loss==4*b+6
    def affine(s):
        d=dict(S(s).d); xc=d.get(1,0)
        hc=(d.get(0,0)-xc*4*10**6*4**power*3)//(4**power*3)
        k=d.get(-1,0)-xc*4*10**6*4**power-hc*4**power
        assert s==xc*x+hc*h+k
        return xc,hc,k
    return [affine(q) for q in xs],affine(returns)

def rawtwo(a,b):
    return M.cat(M.P(),M.pair(0,2,a),M.P(),M.pair(0,2,b),M.pair(0,0),3)

def check_two_collision():
    # The variable case covers b>=3; b=0,1,2 cover all boundaries.
    for a in range(4):
        for b in (0,1,2,3+S.var(3)):
            M.clear()
            z,c,_,_=M.F(rawtwo(a,b),None)
            p=M.pa(z); u=M.drop(z,2*p)
            want=(M.cat(M.B(),M.pair(0,2,b),3) if a%2==0
                  else M.cat(M.B(),M.pair(0 if a==1 else 2,3)))
            cost=(9,13+6*b,21,23+6*b)[a]
            assert u==want and c==cost and p==(cost+1)//2,(a,b,u,c,p)

def check_terminal_boundaries():
    # Literal finite transitions after the collision. Separated lifts
    # cover the unbounded BA^g23 case g>=2, and the one-gap case b>=1.
    cases=[
        ((2,2,3),(2,3),5),
        ((2,2,0,3),(2,2,0),3),
        ((2,2,2,3),(2,2,0),5),
        ((2,2,0,2,2,3),(2,2),13),
        ((2,2,0),(2,3),3),
        ((2,2,2),(2,3),5),
        ((2,3),(2,),3),
        ((2,),(3,),1),
    ]
    for w,want,cost in cases:
        tag,v=raw_core(w)
        u,c,p=literal_normal(v)
        assert u==want and c==cost and p==(cost+1)//2

if __name__=="__main__":
    check_two_collision()
    check_terminal_boundaries()
    for b in range(15):
        print(b,*pop(b))
    print("All residual tail pops and two-gap collision identities certified.")

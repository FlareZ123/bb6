"""Raw44-304 exact macro vs independent primitive interpreter; no proof by testing."""
TABLE = ("1RB","1RF","1RC","0LB","0RD","0RE","1LD","1LB",None,"1RF","0RC","1RA")
def primitive(q,L,R):
    t = TABLE[2*q+(R&1)]
    if t is None: return None
    w,d,s = int(t[0]),t[1],ord(t[2])-65
    if d=="R": return s,(L<<1)|w,R>>1
    return s,L>>1,((R>>1)<<2)|(w<<1)|(L&1)
def runlen(x,b):
    n=0
    while x&1==b:
        n+=1; x>>=1
    return n,x
def macro(L,R):
    if R&3==2: return (L<<1)|1,R>>1,3
    if R&1:
        n,X=runlen(R,1)
        if n==1: return None
        if n%2==0:
            return (L<<(n+1))|((1<<n)-2),X>>1,n+1
        if X&2:
            return (L<<1)|1,(X>>2)<<(n+1),2*n+3
        return (L<<(n+2))|((1<<(n+1))-1),X>>2,n+2
    if not L: return None
    k,T=runlen(L,0)
    m,Y=runlen(T,1)
    return ((Y>>1)<<1)|1,(((R>>2)<<(k+3))|((1<<(k+3))-1))<<(m-1),k+m+4
def tokens(x):
    out=[]
    while x:
        g,x=runlen(x,0); m,x=runlen(x,1)
        out.append((g,m))
    return out
def left_ok(L):
    ts=tokens(L)
    return bool(ts) and all((g in (0,1) if i==0 else g in (1,2)) and
             (m%2==1 if g==(1 if i==0 else 2) else True) for i,(g,m) in enumerate(ts))
def check(limit=200000):
    q=L=R=0; last=None; count=0; states=0
    for step in range(limit+1):
        if q==2:
            states+=1
            assert left_ok(L)
            assert all(m>=2 for _,m in tokens(R))
            if last:
                t,l,r=last
                assert macro(l,r)==(L,R,step-t),(last,(step,L,R),macro(l,r))
                count+=1
            last=step,L,R
        if step==limit: break
        v=primitive(q,L,R)
        assert v is not None,step
        q,L,R=v
    print(states,count)
if __name__=="__main__": check()

"""Exploratory exact-integer H013 orbit accelerator. Not a proof certificate.
Run python3 h013_extended_orbit.py 140. Digits and clock follow H013Separator.
Successful ordinary bulk transitions use the four-frame arithmetic;
unrecognized contexts use recursive normalization with an opaque suffix.
No inference of nonhalting is made from the finite orbit.
"""
import functools
import collections
import sys
sys.setrecursionlimit(10000)
events=[]
def nextstep(q,l,u):
    if q=="A":
        if not u:return 3,"D",l,(1,)
        x=u[0];us=u[1:]
        if x==0:return 1,"C",((l[0]+3,)+l[1:] if l else ()),us
        if x==1:return 2,"E",l,us
        return 3,"D",l,(1,x-2)+us
    if q in "BD":
        if not l:return 5,"E",(),u
        x=l[0];ls=l[1:]
        if x==0:return 2,"D",ls,(1,)+u
        if x==1:return 3,"B",ls,(2,)+u
        if x==2:return 7,"E",(0,)+ls,u
        if x==3:return 5,"C",(0,)+((ls[0]+3,)+ls[1:] if ls else ()),u
        if x==4:return 5,"C",(0,0)+ls,u
        if x==5:return 5,"C",(0,1)+ls,u
        return 5,"E",(x-6,)+ls,u
    if q=="C":
        if not u:return 2,"A",l,()
        x=u[0];us=u[1:]
        if x==0:return 1,"D",l,((us[0]+1,)+us[1:] if us else ())
        if x==1:return 4,"E",l,us
        return 5,"D",l,(1,x-2)+us
    if q=="E":
        if not u:return 1,"A",(1,)+l,()
        x=u[0];us=u[1:]
        if x==0:return 1,"F",(1,)+l,us
        if x==1:return 2,"C",(4,)+l,us
        if x==2:return 3,"E",(1,)+l,us
        return 7,"B",l,(2,1,x-3)+us
    if q=="F":
        if not u:return 5,"B",l,(2,)
        x=u[0];us=u[1:]
        if x==0:return None
        if x==1:return 2,"C",(0,)+l,us
        if x==2:
            if not us:return 4,"A",(2,)+l,()
            y=us[0];ys=us[1:]
            if y==0:return 4,"F",(2,)+l,ys
            if y==1:return 5,"C",(5,)+l,ys
            if y==2:return 6,"E",(2,)+l,ys
            return 7,"D",(2,)+l,(1,y-3)+ys
        return 5,"B",l,(2,x-3)+us
def front(q,l,u):
    return q=="A" or q=="E" and not u or q=="C" and u in ((),(0,)) or q=="F" and u in ((),(2,))
def runopen(q,l,u,lim=100000):
    k=0
    for _ in range(lim):
        if front(q,l,u):return k,q,l,u
        z=nextstep(q,l,u)
        if z is None:return k,"HALT",l,u
        n,q,l,u=z;k+=n
    raise RuntimeError("open cap")
def ctxeval(q,l,u,replies,lim=100000):
    k=0;j=0
    for _ in range(lim):
        if front(q,l,u):return k,q,l,u,j
        if q in "BD" and not l:
            if j>=len(replies):return k,"CALL",l,u,j
            rep=replies[j];j+=1;q=rep[0];u=tuple(map(int,rep[1:]))+u
            continue
        z=nextstep(q,l,u)
        if z is None:return k,"HALT",l,u,j
        n,q,l,u=z;k+=n
    return k,"TIME",l,u,j
def encbits(x,n):
    return sum(((0,0) if x>>i&1 else (4,) for i in range(n)),())
def seal(x,n):
    if n==0:return (1,5)
    return (1,4)+encbits(x,n-1)+((0,1) if x>>(n-1)&1 else (5,))
def decbits(w):
    x=n=i=0
    while i<len(w):
        if w[i]==4:i+=1
        elif w[i:i+2]==(0,0):x|=1<<n;i+=2
        else:return None
        n+=1
    return n,x
def frameenc(f):
    t,n,x=f
    if t=="D":return (1,0)
    if t=="T":return (1,0,1)
    if t=="O":return (1,4)+encbits(x,n)+(0,)
    if t=="S":return seal(x,n)
    raise ValueError(f)
def framedec(w):
    if w==(1,0):return ("D",0,0)
    if w==(1,0,1):return ("T",0,0)
    if w==(1,5):return ("S",0,0)
    if w[:2]!=(1,4):return None
    if w[-1:]==(0,):
        b=decbits(w[2:-1])
        if b is not None:return ("O",*b)
    if w[-1:]==(5,):
        b=decbits(w[2:-1])
        if b is not None:return ("S",b[0]+1,b[1])
    if w[-2:]==(0,1):
        b=decbits(w[2:-2])
        if b is not None:return ("S",b[0]+1,b[1]+(1<<b[0]))
    return None
@functools.lru_cache(maxsize=20000)
def parsenet(w):
    if not w or w[0]!=1:return None
    b=decbits(w[1:])
    if b is not None:return (),b
    for i in range(2,len(w)):
        if w[i]!=1:continue
        f=framedec(w[:i])
        if f is None:continue
        sub=parsenet(w[i:])
        if sub is not None:return (f,)+sub[0],sub[1]
    return None
def netenc(net):
    fr,(n,x)=net
    return sum(map(frameenc,fr),())+(1,)+encbits(x,n)
def netdem(net,r):
    fr,_=net
    for t,w,y in fr:
        if t=="D":r*=2
        elif t!="T":r=(y+r)>>w
    return r
def netsafe(net,r):
    n,x=net[1]
    return x+2*netdem(net,r)<(1<<n)
def netadvance(net,r):
    frames,(n,x)=net
    fs=[];cost=0
    for t,w,y in frames:
        if t=="D":
            cost+=21*r;r*=2;fs.append((t,w,y))
        elif t=="T":
            cost+=28*r;fs.append((t,w,y))
        else:
            q,z=divmod(y+r,1<<w)
            cost+=43*r-(11 if t=="O" else 15)*q+10*(y.bit_count()-z.bit_count())
            r=q;fs.append((t,w,z))
    z=x+2*r
    if z>=1<<n:raise ValueError("unsafe",net,r)
    cost+=43*r+10*(x.bit_count()-z.bit_count())
    return cost,(tuple(fs),(n,z))
def normnet_exc(net):
    fr,(n,x)=net
    assert not netsafe(net,1)
    cost=0;tokens=[]
    while fr:
        t,w,y=fr[0];fr=fr[1:]
        if t=="O":
            assert y==(1<<w)-1
            tok=(1,)*(2*w+4)+(0,);cost+=19+4*w
        elif t=="S":
            assert y==(1<<w)-1
            tok=(2,)+(1,)*(2*w+2)+(0,);cost+=18+4*w
        elif t=="T":
            tok=(2,1,2);cost+=8
        else:
            assert t=="D"
            sub=(fr,(n,x))
            if netsafe(sub,1):
                k,nn=netadvance(sub,1)
                cost+=5+k+9;tok=(1,1,0);fr,(n,x)=nn
            else:
                cost+=5;tok=(1,2)
        tokens.append((t,w,tok))
    assert x+2>=1<<n
    if x==((1<<n)-1):
        q,L,u="E",(1,)+(4,)*n,();cost+=11+10*n
    else:
        assert x==((1<<n)-2)
        q,L,u="C",(4,)*(n+1),(0,);cost+=20+10*n
    events.append((n,x%2,len(tokens),tuple(tokens),q))
    for t,w,tok in reversed(tokens):
        k,q,L,u=feedopen(q,L,u+tok);cost+=k
        if q=="HALT":return cost,q,L,u
    return cost,q,L,u
@functools.lru_cache(maxsize=20000)
def splitnetword(L):
    n=parsenet(L)
    if n is not None:return (),n
    for j in range(1,len(L)):
        if L[j]==1:
            n=parsenet(L[j:])
            if n is not None:return L[:j],n
    return None
@functools.lru_cache(maxsize=10000)
def fprofile(P):
    seen={};prefixes=[];cc=[0];kk=[0];cur=P
    for j in range(1000):
        if cur in seen:return prefixes,cc,kk,seen[cur]
        if len(cur)>max(1000,len(P)+100):return prefixes,cc,kk,None
        seen[cur]=j;prefixes.append(cur)
        k,q,L,U,n=ctxeval("D",cur,(),["F"]*1000)
        if q!="F" or U:return prefixes,cc,kk,None
        cc.append(cc[-1]+n);kk.append(kk[-1]+k);cur=L
    prefixes.append(cur)
    return prefixes,cc,kk,None
def profile_advance(P,r):
    if not P:return r,0,()
    pref,cc,kk,cyc=fprofile(P)
    if r<len(pref):return cc[r],kk[r],pref[r]
    if cyc is None:return None
    period=len(pref)-cyc
    z,s=divmod(r-cyc,period)
    return cc[cyc]+z*(cc[-1]-cc[cyc])+(cc[cyc+s]-cc[cyc]),kk[cyc]+z*(kk[-1]-kk[cyc])+(kk[cyc+s]-kk[cyc]),pref[cyc+s]
def general_advance(L,r):
    z=splitnetword(L)
    if z is None:return None
    P,net=z;p=profile_advance(P,r)
    if p is None:return None
    dem,k,P2=p
    if not netsafe(net,dem):return None
    c,nt=netadvance(net,dem)
    return k+c,P2+netenc(nt)
def can_advance(L,r):
    z=splitnetword(L)
    if z is None:return False
    P,net=z;p=profile_advance(P,r)
    return p is not None and netsafe(net,p[0])
@functools.lru_cache(maxsize=100000)
def normalize(L):
    if not L:return 5,"E",(),()
    net=parsenet(L)
    if net is not None:
        if netsafe(net,1):
            k,nt=netadvance(net,1)
            return k,"F",netenc(nt),()
        return normnet_exc(net)
    j=1
    for jj in range(1,len(L)):
        if L[jj]==1 and parsenet(L[jj:]) is not None:
            j=jj;break
    P,T=L[:j],L[j:];q="D";U=();k=0
    for _ in range(100000):
        if front(q,P,U):return k,q,P+T,U
        if q in "BD" and not P:
            kk,q,T,UU=normalize(T);k+=kk;U=UU+U
            if q=="HALT":return k,q,T,U
            continue
        z=nextstep(q,P,U)
        if z is None:return k,"HALT",P+T,U
        kk,q,P,U=z;k+=kk
    raise RuntimeError("context cap",q)
def feedopen(q,L,U):
    k=0
    for _ in range(100000):
        if front(q,L,U):return k,q,L,U
        if q in "BD":
            kk,q,L,V=normalize(L);k+=kk;U=V+U
            if q=="HALT":return k,q,L,U
            continue
        if q=="F" and U[:2]==(1,2):
            t=0
            while U[2*t:2*t+2]==(1,2):t+=1
            lo,hi=0,t+1
            while hi-lo>1:
                m=(lo+hi)//2
                if can_advance(L,(1<<m)-1):lo=m
                else:hi=m
            if lo:
                r=(1<<lo)-1
                kk,LL=general_advance(L,r)
                k+=21*r-5*lo+kk
                L=(1,0)*lo+LL;U=U[2*lo:]
                continue
        z=nextstep(q,L,U)
        if z is None:return k,"HALT",L,U
        kk,q,L,U=z;k+=kk
    raise RuntimeError("feed cap",q)
def fastareturn(L):
    q="A";U=();k=0
    for _ in range(10000):
        z=nextstep(q,L,U)
        if z is None:return k,"HALT",L,U
        kk,q,L,U=z;k+=kk
        kk,q,L,U=feedopen(q,L,U);k+=kk
        if q in ("A","HALT"):return k,q,L,U
    raise RuntimeError("A cap")
def aparse(L):
    if not L or L[0]!=4:return None
    a=0
    while L[2*a+1:2*a+3]==(1,0):a+=1
    return a,L[2*a+1:]
def fast_aadvance(L,limit=100000):
    p=aparse(L)
    if p is None:return None
    a,T=p
    if splitnetword(T) is None:return None
    if not can_advance(T,1<<a):return None
    lo,hi=1,2
    while hi<=limit and can_advance(T,((1<<hi)-1)<<a):
        lo,hi=hi,2*hi
    hi=min(hi,limit+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if can_advance(T,((1<<m)-1)<<a):lo=m
        else:hi=m
    b=((1<<lo)-1)<<a
    k,T2=general_advance(T,b)
    return 2*lo,15*lo+21*b+k,(4,)+(1,0)*(a+lo)+T2
def safecap(net):
    fs,(w,x)=net;c=((1<<w)-1-x)//2
    for t,n,v in reversed(fs):
        if t=="D":c//=2
        elif t in "OS":c=(c+1)*(1<<n)-1-v
    return c
def caprow(L):
    a,T=aparse(L) or (None,())
    z=splitnetword(T)
    if z is None:return None
    P,nt=z;fs,(w,x)=nt
    if P not in ((),(1,)) or x%2:return None
    m=w-1+sum(n for t,n,v in fs if t in "OS")-sum(t=="D" for t,n,v in fs)
    return m,a-len(P),safecap(nt)+1,w
def main(epochs):
    L=();i=clock=0;rows=[]
    for e in range(epochs):
        h=fast_aadvance(L)
        if h:
            t,k,L=h;i+=t;clock+=k
        before=len(events);old=caprow(L)
        for _ in range(2 if aparse(L) else 1):
            k,q,L,U=fastareturn(L);clock+=k;i+=1
            if q!="A":print("TERMINAL",q,i,L,U);return
        new=caprow(L)
        if len(events)>before and old is not None and new is not None and new[3]>old[3]:
            rows.append((old,new))
        if e%20==0:print("epoch",e,"A",i,"capacity",new,"exceptions",len(events),flush=True)
    print("END",i,caprow(L),"clock",clock,"exceptions",len(events))
    print("pre exponent equality",sum(m==b for (m,b,s,w),_ in rows),len(rows))
    print("post gaps",collections.Counter(m-b for _,(m,b,s,w) in rows))
    print("post offset bound",sum(0<=2**m-s<2**b for _,(m,b,s,w) in rows),len(rows))
if __name__=="__main__":
    print("grammar counterexample",runopen("D",tuple(map(int,"10140144014")),()))
    main(int(sys.argv[1]) if len(sys.argv)>1 else 140)

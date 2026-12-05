"""Investigate exceptional recovery grammar, not a proof or Cover certificate.
Instrumentation only; all ordinary-range and raw steps come from existing explorer.
"""
import h013_extended_orbit as h
import collections, sys
from functools import lru_cache

counts=collections.Counter()
shapes=collections.Counter()
bad=[]
depth=0
max_depth=0
budget_rows=[]
epochs=0

def cparse(w):
    # C-chain: bits followed by 01, repeat; final bare bits.
    blocks=[]
    while True:
        j=0
        while j<len(w):
            if w[j]==4:j+=1
            elif w[j:j+2]==(0,0):j+=2
            else:break
        b=h.decbits(w[:j])
        if j==len(w):return blocks,b
        if w[j:j+2]!=(0,1):return None
        blocks.append(b);w=w[j+2:]

@lru_cache(maxsize=20000)
def tparse(w):
    # Outer ordinary F frames, then transient with delimiter 1 or 2,
    # optionally followed by 1, over a C-chain.
    if not w or w[0]!=1:return None
    j=1
    while j<len(w):
        if w[j]==4:j+=1
        elif w[j:j+2]==(0,0):j+=2
        else:break
    b=h.decbits(w[1:j])
    if j<len(w):
        if w[j]==1 and cparse(w[j+1:]) is not None:
            return [],("one",b,cparse(w[j+1:]))
        if w[j:j+2]==(2,1) and cparse(w[j+2:]) is not None:
            return [],("two",b,cparse(w[j+2:]))
    for i in range(2,len(w)):
        if w[i]!=1:continue
        f=h.framedec(w[:i])
        if f is None:continue
        sub=tparse(w[i:])
        if sub:return [f]+sub[0],sub[1]
    return None

def cls(q,L,U):
    if q=="C" and U==(0,):return "C0chain" if cparse(L) else "C0other"
    if q=="E" and not U:return "Echain" if L[:1]==(1,) and cparse(L[1:]) else "Eother"
    if q=="F":
        if h.parsenet(L):return "F2net" if U==(2,) else "Fnet"
        if tparse(L):return "F2trans" if U==(2,) else "Ftrans"
        return ("F2other" if U==(2,) else "Fother")
    return q+str(U)

def token_name(t,w,tok):
    if t=="D":return "first" if tok==(1,2) else "second"
    return {"O":"counter","S":"sealed","T":"pass"}[t]

# Capture the finite control contexts actually needed outside the
# extended radix grammar. No assertion that this set is closed.
ctx_counts=collections.Counter()
ctx_examples={}
orig_norm=h.normalize
@lru_cache(maxsize=100000)
def norm_instrument(L):
    if not L:return 5,"E",(),()
    net=h.parsenet(L)
    if net is not None:
        if h.netsafe(net,1):
            k,nt=h.netadvance(net,1)
            return k,"F",h.netenc(nt),()
        return h.normnet_exc(net)
    j=1
    for jj in range(1,len(L)):
        if L[jj]==1 and h.parsenet(L[jj:]) is not None:
            j=jj;break
    P,T=L[:j],L[j:];P0=P;q="D";U=();k=0;rs=[];tc=0
    for _ in range(100000):
        if h.front(q,P,U):
            key=(P0,tuple(rs),q,P,U,k-tc)
            ctx_counts[key]+=1
            if len(P0)<=12 and len(rs)<=12:
                ctx_examples[key]=ctx_examples.get(key,0)+1
            return k,q,P+T,U
        if q in "BD" and not P:
            kk,q,T,UU=norm_instrument(T);tc+=kk;k+=kk;rs.append(q+''.join(map(str,UU)));U=UU+U
            if q=="HALT":return k,q,T,U
            continue
        z=h.nextstep(q,P,U)
        if z is None:return k,"HALT",P+T,U
        kk,q,P,U=z;k+=kk
    raise RuntimeError("context cap",q)
h.normalize=norm_instrument

orig=h.normnet_exc
def instrument(net):
    global depth,max_depth
    depth+=1;max_depth=max(max_depth,depth)
    try:
        # identical descent, retaining actual frames and phase changes
        fr,(n,x)=net
        assert not h.netsafe(net,1)
        nominal=n-1;minimum=nominal;worst=1
        for t,w,y in reversed(fr):
            nominal+=w if t in 'OS' else -1 if t=='D' else 0
            minimum=min(minimum,nominal)
        for t,w,y in fr:
            if t=='D':worst*=2
            elif t in 'OS':worst=((worst+(1<<w)-1)>>w)+1
            else:worst+=1
        budget_rows.append((n,nominal,minimum,worst,1<<n,len(fr)))
        cost=0;tokens=[]
        while fr:
            t,w,y=fr[0];fr=fr[1:]
            if t=="O":
                assert y==(1<<w)-1;tok=(1,)*(2*w+4)+(0,);cost+=19+4*w
            elif t=="S":
                assert y==(1<<w)-1;tok=(2,)+(1,)*(2*w+2)+(0,);cost+=18+4*w
            elif t=="T":tok=(2,1,2);cost+=8
            else:
                sub=(fr,(n,x))
                if h.netsafe(sub,1):
                    k,nn=h.netadvance(sub,1)
                    cost+=5+k+9;tok=(1,1,0);fr,(n,x)=nn
                else:cost+=5;tok=(1,2)
            tokens.append((t,w,tok))
        if x==((1<<n)-1):
            q,L,u="E",(1,)+(4,)*n,();cost+=11+10*n
        else:
            assert x==((1<<n)-2);q,L,u="C",(4,)*(n+1),(0,);cost+=20+10*n
        h.events.append((n,x%2,len(tokens),tuple(tokens),q))
        shapes[(n%2,x%2,cls(q,L,u))]+=1
        for t,w,tok in reversed(tokens):
            a=cls(q,L,u)
            old=L
            k,q,L,u=h.feedopen(q,L,u+tok);cost+=k
            b=cls(q,L,u);name=token_name(t,w,tok)
            counts[(a,name,b)]+=1
            if (a.endswith("other") or b.endswith("other")) and len(bad)<15:
                bad.append((epochs,a,name,w,b,''.join(map(str,old)),''.join(map(str,L))))
            if q=="HALT":return cost,q,L,u
        return cost,q,L,u
    finally:
        depth-=1

h.normnet_exc=instrument
L=();clock=i=0
for e in range(int(sys.argv[1]) if len(sys.argv)>1 else 250):
    epochs=e
    z=h.fast_aadvance(L)
    if z:t,k,L=z;i+=t;clock+=k
    for _ in range(2 if h.aparse(L) else 1):
        k,q,L,u=h.fastareturn(L);clock+=k;i+=1
        if q!="A":print("TERMINAL",q,i);raise SystemExit(1)
    if e%50==0:print("epoch",e,"A",i,"events",len(h.events),"max nested exception depth",max_depth,flush=True)
print("TRANSITIONS")
for key,n in sorted(counts.items()):print(key,n)
print("unparsed examples",bad[:3])
print("CONTEXTS",len(ctx_counts),"max prefix",max(map(lambda k:len(k[0]),ctx_counts),default=0))
for key,n in ctx_examples.items():
    if n>=2 or len(key[0])<=6:print("CTX",key,n)


print("BUDGET CHECK",len(budget_rows),"minimum suffix exponent",min(r[2] for r in budget_rows),
      "pessimistic budget failures",sum(r[3]>r[4] for r in budget_rows))
print("first failures",[(n,m,j,k.bit_length(),s.bit_length(),l) for n,m,j,k,s,l in budget_rows if k>s][:10])
print("min margin (bit-length)",min(s.bit_length()-k.bit_length() for n,m,j,k,s,l in budget_rows))

#!/usr/bin/env python3
"""F344 suffix request acceleration; conditional on Agent7's saved frontier.
No third-party dependencies. Reconstructs the first non-F3 return and the
full prefix at that event. Original bit-table-derived 4-cell transitions.
"""
TABLE="1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF".replace("_","")
SEED="199986596661866196199986596659658618618661966618665861866196186598618619965866586599965861861861866186586661961986599665865866596186199665961866596186659661830C8"
def hx(s): return ''.join(format(x,'X') for x in s)
def word(s): return [int(x,16) for x in s]
def table():
    out={}
    for q in range(6):
        for o in range(4):
            for b in range(16):
                x,y,z,c=q,o,b,0
                while 0<=y<4:
                    bit=(z>>(3-y))&1
                    w,d,n=TABLE[6*x+3*bit:6*x+3*bit+3]
                    if w=='-':
                        out[q*4+o,b]=None
                        break
                    z=(z&~(1<<(3-y)))|(int(w)<<(3-y))
                    y+=1 if d=='L' else -1
                    x=ord(n)-65
                    c+=1
                    assert c<=13
                else:
                    out[q*4+o,b]=(x*4+(0 if y==4 else 3),1 if y==4 else -1,z,c)
    assert sum(t is None for t in out.values())==53
    return out
T=table()
def parse(s):
    seg=[];i=0
    while i<len(s) and s[i] in (1,5):
        x=i;i+=1;ys=i
        while i<len(s) and s[i] in (8,9):i+=1
        r=i-ys
        if r==0 or any(b!=9 for b in s[ys:i-1]):return seg,x
        y=i-1;fs=i
        while i<len(s) and s[i]==6:i+=1
        k=i-fs
        if k==0 or i==len(s) or s[i]>=8:return seg,x
        seg.append((x,y,r,k))
    return seg,i
def p_cost(k):
    return 14 if k==1 else 69*3**(k-2)-9
def advance(N,s,seg):
    out=s[:];cost=0
    for x,y,r,k in seg:
        E=(N+int(s[x]==5))//2
        cost+=3*N+15*E
        M=E;e=E
        for _ in range(r-1):
            cost+=30*M+4*e
            e=2*M;M*=3
        H=(M+int(s[y]==9))//2
        cost+=7*M+4*e+(9+p_cost(k))*H
        out[x]=s[x]^(4*(N%2));out[y]=s[y]^(M%2)
        N=H*3**(k-1)
    return N,out,cost
def minN(K,s,seg):
    for x,y,r,k in reversed(seg):
        H=(K+3**(k-1)-1)//3**(k-1)
        M=max(0,2*H-int(s[y]==9))
        E=(M+3**(r-1)-1)//3**(r-1)
        K=max(0,2*E-int(s[x]==5))
    return K
def G(s,cap=1000000):
    q=12;i=0;cost=0
    for j in range(cap):
        if i<0:return ('ok' if q==23 and s[0]<8 else 'wrong_return',q,i,cost,j)
        if i>=len(s):s.append(0)
        t=T[q,s[i]]
        if t is None:return ('halt',q,i,cost,j)
        q,d,s[i],c=t;i+=d;cost+=c
    return ('cap',q,i,cost,cap)
def find_exception(s):
    totalN=totalcost=0
    for epoch in range(100):
        seg,cut=parse(s)
        tail=s[cut:];states=[tail[:]];costs=[0];seen={bytes(tail)}
        for j in range(100000):
            r=G(tail)
            if r[0]!='ok':break
            if bytes(tail) in seen:raise RuntimeError("safe tail cycle")
            seen.add(bytes(tail));states.append(tail[:]);costs.append(costs[-1]+r[3])
        else:raise RuntimeError("tail search cap")
        assert r[0]!='cap'
        N=minN(j+1,s,seg);assert N>0
        t,b,c=advance(N-1,s,seg)
        assert t<=j and advance(N,s,seg)[0]>j
        b[cut:]=states[t]
        totalN+=N-1;totalcost+=c+costs[t]
        pre=b[:]
        r0=G(b,10000000)
        totalN+=1;totalcost+=r0[3]
        print("epoch",epoch,"cut",cut,"tailgood",j,"delta",N,"count",totalN,
              "cost",totalcost,"full",r0[:4],"post",hx(b))
        if r0[0]!='ok':
            return totalN,totalcost-r0[3],pre,r0
        s=b
    raise RuntimeError("epoch cap")
def full_pre(N,success_cost,pre):
    s=0;n=10;prefixcost=0
    while s+3**(n-1)<N:
        s+=3**(n-1);prefixcost+=69*3**(n-2)+2;n+=1
    budget=N-s-1
    b=[6]*n+[1]
    q=4;i=0;cost=0
    for _ in range(100000):
        if i==n and q==12:
            if budget==0:
                assert b[n]<8
                b[n:]=pre
                return n,i,q,b,success_cost+prefixcost+cost
            budget-=1;i-=1;q=23;continue
        if 0<=i<n and q in (4,8,12):
            k=n-i;typ=None
            if b[i:n]==[6]*k and q in (4,12):typ='P' if q==4 else 'Q'
            if b[i:n]==[2]+[6]*(k-1) and q==8:typ='R'
            if typ:
                count=3**(k-1)*(2 if typ=='Q' else 1)
                if count<=budget:
                    pc=p_cost(k)
                    c=pc if typ=='P' else pc-2 if typ=='R' else 25 if k==1 else 2*pc-3
                    budget-=count;cost+=c;b[i]=2;i-=1;q=7;continue
        assert 0<=i<=n
        t=T[q,b[i]];assert t is not None
        q,d,b[i],c=t;i+=d;cost+=c
    raise RuntimeError("prefix search cap")
def main():
    seed=word(SEED);seg,cut=parse(seed)
    assert len(seg)==41 and cut==155
    b=seed[:];cost=0
    for n in range(1,1001):
        r=G(b);assert r[0]=='ok';cost+=r[3]
        t,a,c=advance(n,seed,seg)
        assert t==0 and a==b and c==cost
    N,c,pre,r=find_exception(seed)
    assert (N,c,r[:4])==(23572119538,100465642518735,('wrong_return',11,-1,1277))
    n,i,q,b,cost=full_pre(N,c,pre)
    assert (n,i,q,cost)==(23,23,12,101007801268078)
    assert hx(b[:n])=="D8D8DD998DDCDCD8D99DD99"
    print("FULL PRE",n,i,q,cost,hx(b))
if __name__=="__main__":main()

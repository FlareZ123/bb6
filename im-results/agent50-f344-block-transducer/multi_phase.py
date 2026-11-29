#!/usr/bin/env python3
"""Replay four accelerated F344 phases, with exact finite intervening bridges.

Uses the conditional segment acceleration and P/Q/R identities documented
in SuffixAcceleration.md and MultiPhasePump.md. No heuristic frontier search.
The literal bit checker pump_verify.cpp independently verifies the last
finite continuation and translated pump.
"""
from suffix_acceleration import parse, advance, minN, hx, G, T, TABLE, SEED, word, p_cost

def first(s):
    N=cost=0
    for epoch in range(100):
        seg,cut=parse(s);tail=s[cut:];states=[tail[:]];costs=[0]
        for j in range(100000):
            r=G(tail)
            if r[0]!='ok':break
            states.append(tail[:]);costs.append(costs[-1]+r[3])
        else:raise RuntimeError('tail cap')
        assert r[0]=='wrong_return'
        k=minN(j+1,s,seg);assert k>0
        t,b,c=advance(k-1,s,seg);assert t<=j and advance(k,s,seg)[0]>j
        b[cut:]=states[t];N+=k-1;cost+=c+costs[t];pre=b[:]
        r=G(b,10000000)
        if r[0]!='ok':return N+1,cost,pre,r
        N+=1;cost+=r[3];s=b
    raise RuntimeError('epoch cap')

def fullpre(mode,n0,N,success_cost,pre):
    s=0;n=n0;prefixcost=0
    count=lambda n:3**(n-1+mode)
    overhead=lambda n:69*3**(n-1)+48 if mode else (25 if n==1 else 69*3**(n-2)+2)
    while s+count(n)<N:
        s+=count(n);prefixcost+=overhead(n);n+=1
    budget=N-s-1;shift=3*mode;cut=n+shift
    b=([3,3,0] if mode else [])+[6]*n+[1];q=4+mode;i=0;cost=0
    for _ in range(100000):
        if i==cut and q==12:
            if budget==0:
                assert b[cut]<8
                b[cut:]=pre
                return n,N-s,i,q,b,success_cost+prefixcost+cost
            budget-=1;i-=1;q=23;continue
        if shift<=i<cut and q in (4,8,12):
            k=cut-i;typ=None
            if b[i:cut]==[6]*k and q in (4,12):typ='P' if q==4 else 'Q'
            if b[i:cut]==[2]+[6]*(k-1) and q==8:typ='R'
            if typ:
                num=3**(k-1)*(2 if typ=='Q' else 1)
                if num<=budget:
                    pc=p_cost(k)
                    c=pc if typ=='P' else pc-2 if typ=='R' else 25 if k==1 else 2*pc-3
                    budget-=num;cost+=c;b[i]=2;i-=1;q=7;continue
        assert 0<=i<=cut
        t=T[q,b[i]];assert t is not None
        q,d,b[i],c=t;i+=d;cost+=c
    raise RuntimeError('prefix cap')

def bridge(b,q,i,steps,mode,n,return_state=False):
    a=dict(enumerate(b));remaining=steps
    while remaining:
        t=T[q,a.get(i,0)];assert t is not None
        if t[3]>remaining:
            x,y=divmod(q,4);z=a.get(i,0)
            for _ in range(remaining):
                k=6*x+3*((z>>(3-y))&1)
                w,d,p=TABLE[k:k+3];assert w!='-'
                z=(z&~(1<<(3-y)))|(int(w)<<(3-y));y+=1 if d=='L' else -1;x=ord(p)-65
                assert 0<=y<4
            q=4*x+y;a[i]=z;break
        q,d,a[i],c=t;i+=d;remaining-=c
    assert q//4==1
    h=-4*i-q%4
    ones={-4*j-o for j,v in a.items() for o in range(4) if (v>>(3-o))&1}
    assert all(p<h for p in ones)
    top=h+mode;bottom=min(ones)
    out=[sum(int(p-o in ones)<<(3-o) for o in range(4)) for p in range(top,bottom-1,-4)]
    assert out[:3*mode+n]==([3,3,0] if mode else [])+[6]*n
    suffix=out[3*mode+n:]
    return (suffix,q,i,a) if return_state else suffix

def main():
    data=[
        (23572119538,101008052767169,34674122,1,2),
        (1654991712,5836482017013998,1137809,0,4),
        (910086158573,82249544293431259,194761,0,3),
        (30698655160586,421813365272594696,None,None,None)]
    mode=0;n=10;s=word(SEED);step=251499091
    for j,(calls,want,delta,newmode,newn) in enumerate(data):
        N,c,pre,r=first(s);assert N==calls and r[0]=='wrong_return' and r[1]==11
        nb,k,i,q,b,cost=fullpre(mode,n,N,c,pre);step+=cost;assert step==want
        print('phase',j,'event',step,'head',i,'q',q,'word',hx(b),flush=True)
        if delta is None:
            assert i==29 and q==12
            assert hx(b)=="CDDCD9CD8DD98DCD99D8D9CDCDDDD5996658666596730C332C332C30CCB2CCB32CCB2CC32C330CC32C30CCB2CCCB2C3332CC30CB32618619C30C30C33332C32CB2C30C30C30CC30C30C30C3330C330CC32CB2CC32C30C330CB0C30CCB2C330CB30CCB0CB0C30C30C330C30C3332C332C30CCB30CB2C30CC30C30CCC30C30C30CC30C30CCB2CC30619"
            break
        s=bridge(b,q,i,delta,newmode,newn);step+=delta;mode=newmode;n=newn
        print('next',step,mode,n,hx(s),flush=True)

if __name__=='__main__':main()

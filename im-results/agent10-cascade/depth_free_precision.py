#!/usr/bin/env python3
"""Exact integer regression for the depth-free precision recurrence (#746).
Prepared entries, not a blank-root certificate. No floating point.
"""
from random import Random

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def G(k):
    return (8 << k) - 2*k - 3

def level(x,k):
    while x >= G(k+1):
        k+=1
    assert G(k)<=x<G(k+1)
    return k

def exit_level(x,k):
    if x==G(k):
        return ("fatal",)
    v=2*k+5
    Q=(16<<k)+v
    n=0
    while True:
        assert G(k)<x<G(k+1) and (Q-x)%2==0
        q=(Q-x)//2
        n+=1
        if q%2:
            P=(Q-q)//2
            assert 6*(1<<k)+1<=P<=8*(1<<k)-1
            t=v2(P)
            y=3**(t+1)*(P>>t)
            return ("odd",y,level(y,k+1),n,t)
        x=Q-q
        if x>=G(k+1):
            return ("even",x,k+1,n,0)

def first(J,delta):
    x=(8<<J)+2*J+5-2*delta
    e=exit_level(x,J)
    assert e[0]=="odd"
    _,y,k,n,t=e
    m=n-1
    c=J+(5-(delta>>m))//2
    assert t==v2(c)
    a=J+1-m-t
    C=3**(t+1)*((1<<(m+2))-1)
    b=3**(t+1)*(c>>t)
    assert y==(1<<a)*C+b
    return y,k,a,C,b

def check_chain(x,k,a,C,b,limit,counts):
    Q0=1<<a; B0=abs(b)+2*k+5; F=1
    for _ in range(limit):
        v=2*k+5; Q=1<<a; B=abs(b)+v
        assert x==Q*C+b and C>0 and C%2==1 and C%3==0 and b%3==0
        assert Q0*B<=Q*B0*F
        if B*(v+1)>=Q:
            counts["precision exhausted"]+=1; return
        e=exit_level(x,k)
        assert e[0]!="fatal"
        if e[0]=="even":
            assert e[1]!=G(e[2])
            counts["safe even return"]+=1; return
        _,y,k1,w,t=e
        v1=2*k1+5; f=3**(t+1)*(2*v1+1)
        T=((1<<w)-1)*v+b
        if b==v:
            M=1<<(k+4-a)
            D=M-C
            assert w==a and D>=v+2
            q=(D-v)//2
            assert q>0 and t==v2(q)
            a1=k+3-t; C1=3**(t+1); b1=-C1*(q>>t)
            counts["primary"]+=1
        elif T==0:
            assert w+t+1==a and Q<=B*3**(t+1)
            counts["secondary"]+=1; return
        else:
            h=w+t+1
            assert h<a and T%(1<<h)==0
            M=1<<(k+4-a)
            a1=a-h
            C1=3**(t+1)*(((1<<w)-1)*M+C)
            b1=3**(t+1)*(T//(1<<h))
            counts["ordinary"]+=1
        assert y==(1<<a1)*C1+b1
        assert Q*(abs(b1)+v1)<=(1<<a1)*B*f
        F*=f
        x,k,a,C,b=y,k1,a1,C1,b1
    counts["limit"]+=1

def main():
    from collections import Counter
    counts=Counter()
    for J in range(32,129):
        for delta in range(J+3,2*J+4):
            check_chain(*first(J,delta),40,counts)
    rng=Random(746)
    for _ in range(2000):
        J=rng.randrange(129,2001)
        delta=rng.randrange(J+3,2*J+4)
        check_chain(*first(J,delta),80,counts)
    # Prepared primary-to-secondary families from the prior signed dossier.
    # These are deliberately not claimed reachable from a genuine even entry.
    for k in range(101,502,3):
        v=2*k+5; w=2; q=v+2; D=v+2*q
        e=1
        while (1<<e)<2*D or (1<<e)%3!=D%3:
            e+=1
        a=k+4-e; C=(1<<e)-D; b=v
        check_chain((1<<a)*C+b,k,a,C,b,2,counts)
    print(dict(sorted(counts.items())))

if __name__=="__main__":
    main()

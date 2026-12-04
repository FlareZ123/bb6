"""Independent direct scan/decoder and accelerated prefix diagnostics."""
import random
from collections import Counter
from importlib.machinery import SourceFileLoader
from pathlib import Path
m=SourceFileLoader('gap_explore',str(Path(__file__).with_name('deep-replay.py'))).load_module()

def flat(G):return [g for g,n in G for _ in range(n)]
def pack(G):return m.join((g,1) for g in G)

def direct(f,G):
    G=list(G);T=[False];p='a';c=0;gs=Counter()
    while True:
        if p=='a':
            if not G:c+=4;a=1;T=[False,False]+T;break
            g=G.pop(0)
            if g==0:c+=3;a=2;break
            if g==1:c+=3;p='f';continue
            if g==2:c+=4;p='b';T=[False]+T;continue
            if g==3:c+=4;T=[False,False]+T;continue
            c+=4;a=1;G=[g-4]+G;T=[False,False]+T;break
        if p=='b':
            if not G:c+=4;a=1;T=[False,False]+T;break
            g=G.pop(0)
            if g==0:
                c+=5;T=[True]+T
                if not G:a=1;break
                h=G.pop(0)
                if h==0:p='a';continue
                a=1;G=[h-1]+G;break
            if g==1:c+=4;T=[False]+T;continue
            if g==2:c+=4;T=[False,False]+T;p='a';continue
            c+=4;a=1;G=[g-3]+G;T=[False,False]+T;break
        if p=='f':
            if G and G[0]==0:return None,c,gs
            g=G[0] if G else -1;gs[g]+=1
            if f=='0RA':c+=1;a=1;T=[False]+T;break
            if f=='1RA':c+=1;a=1;T=[False]+T;G=[0]+([G[0]-1]+G[1:] if G else []);break
            if f=='0RE':c+=2;a=2;T=[False]+T;G=[G[0]-1]+G[1:] if G else [];break
            if f=='0RB':c+=4;a=2;G=[G[0]+1]+G[1:] if G else [];break
            if f=='1LB':
                if G and g==1:c+=6;a=2;G=[G[1]+3]+G[2:] if len(G)>1 else [];break
                c+=4;a=2;T=[False]+T;G=[G[0]-1]+G[1:] if G else [];break
            if f=='1LA':
                c+=1;T=[False,False]+T
                if G and g==1:G=G[1:];p='a';continue
                a=1;G=[G[0]-2]+G[1:] if G else [];break
    while len(T)>=2:
        b,h=T[:2];T=T[2:]
        if not b:c+=a+4;G=[a+1]+G
        else:c+=a+13;G=[2,a-1]+G
        a=3 if h else 2
    if not T:
        if a==1:c+=6
        elif a==2:c+=18;G=[2,0]+G
        else:c+=19;G=[2,1]+G
    elif T[0]:c+=a+19;G=[2,a-1]+G
    else:c+=a+10;G=[a+1]+G
    return G,c,gs

rng=random.Random(46)
for f in ('0RA','1RA','0RE','0RB','1LB','1LA'):
    for i in range(5000):
        G=[rng.randrange(8) for _ in range(rng.randrange(50))]
        H,c,gs=m.step(f,pack(G)); H=None if H is None else flat(H)
        assert (H,c,gs)==direct(f,G),(f,G,(H,c,gs),direct(f,G))
    for i in range(3000):
        G=pack([3]*rng.randrange(10)+[2,0]+[3]*rng.randrange(20)+[rng.randrange(6) for _ in range(rng.randrange(12))]);L=rng.randrange(200);B=rng.choice([None,rng.randrange(150)-10])
        H,r,c,gs,s=m.odd(f,G,L,Counter(budget=100000),B)
        J=G;cc=0;gg=Counter()
        for k in range(r):
            if B is not None:assert B-3*k+m.lead(J)>=1
            J,d,gate=m.step(f,J);assert m.classify(J)=='odd';cc+=d;gg.update(gate)
        assert (J,cc,gg)==(H,c,gs),(f,G,L,B,r,s)
        if B is not None and r:assert B-3*r+m.lead(H)>=0
    print(f,'5000 direct recurrence and 3000 accelerated-prefix comparisons passed')

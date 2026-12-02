"""Exact canonical section return of the six alternating-gap machines.
Input: finite nearest-first natural gaps G at A1, right runs (2,1).
Output: (next G, successful primitive step count), or (None,count) for F1.
"""
from collections import deque
FAMILIES=('0RB','0RE','1LB','1LA','1RA','0RA')
def section(f,G):
    if f not in FAMILIES: raise ValueError(f)
    G=deque(G); V=[1]; cost=0
    def peek(): return G[0] if G else None
    def dec(n):
        if G: G[0]-=n
    while True:
        g=G.popleft() if G else None
        if g==3:
            V.extend((1,1)); cost+=4;continue
        if g==2:
            k=0
            while peek()==1: G.popleft();k+=1
            t=peek();V.extend([1]*k)
            if t==0:
                G.popleft();V.extend((1,2));cost+=9+4*k
                if peek()==0: G.popleft();continue
                dec(1);a=1;break
            V.extend((1,1,1));cost+=8+4*k
            if t==2:G.popleft();continue
            dec(3);a=1;break
        if g==0:a=2;cost+=3;break
        if g is None or g>=4:
            if g is not None:G.appendleft(g-4)
            V.extend((1,1));a=1;cost+=4;break
        assert g==1
        t=peek()
        if t==0:return None,cost+3
        if f=='0RB':dec(-1);a=2;cost+=7;break
        if f in ('0RE','1LB'):
            if f=='1LB' and t==1:
                G.popleft();dec(-3);a=2;cost+=9;break
            dec(1);V.append(1);a=2;cost+=5 if f=='0RE' else 7;break
        if f=='1LA':
            V.extend((1,1));cost+=4
            if t==1:G.popleft();continue
            dec(2);a=1;break
        if f=='1RA':dec(1);G.appendleft(0)
        V.append(1);a=1;cost+=4;break
    # Reverse the order of right-run processing. V[0]=1 is original far tail.
    if len(V)%2==0:
        out=[2,V[0]-1];i=1;cost+=V[0]+17
    else:out=[];i=0;cost+=6
    while i+1<len(V):
        b,c=V[i:i+2];i+=2
        if b==1:out.append(c+2);cost+=c+5
        else:out.extend((2,c));cost+=c+14
    b=V[-1];assert i==len(V)-1
    if b==1:out.append(a+1);cost+=a+4
    else:out.extend((2,a-1));cost+=a+13
    out.extend(G)
    return out,cost

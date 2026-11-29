"""E-return map and independent sparse-tape differential regression."""
from itertools import product
M='1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC'
T=[None if a=='---' else (int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65) for row in M.split('_') for a in (row[:3],row[3:])]
def norm(s): return s.rstrip('0')
def prefix(s,n): return (s+'0'*n)[:n]
def ret(L,R):
    c=len(L)-len(L.lstrip('1'))
    assert c>=1
    tail=L[c:]
    if prefix(tail,2)=='01':
        u=tail[2:]
        if prefix(u,1)=='0':
            return norm('1'+u[1:]),norm('1'*(c+1)+'0'+R),c+4,1
        return norm('110'+u[1:]),norm('1'*(c-1)+'0'+R),c+8,1
    P='01'+tail[2:]; W='1'*c+'0'+R; n=c+4
    while True:
        if prefix(W,1)=='0':
            assert P.startswith('010')
            if prefix(W,2)=='00':return norm('1'+P[1:]),norm('1'+W[2:]),n+4,1
            return norm('1'+P[3:]),norm('111'+W[2:]),n+6,1
        if prefix(W,3)=='101':P='010'+P;W=W[3:];n+=5;continue
        if prefix(W,4)=='1101':P='0101'+P;W=W[4:];n+=4;continue
        if prefix(W,3)=='111':return norm('11'+P),norm(W[3:]),n+4,1
        if prefix(W,3)=='100':return norm('110'+P),norm(W[4:]),n+5,int(prefix(W,4)[3])
        if prefix(W,4)=='1100':return norm('1101'+P),norm(W[5:]),n+4,int(prefix(W,5)[4])
        raise AssertionError(W)
def primitive(L,R):
    q,h,t=4,0,{0}|{-i-1 for i,b in enumerate(L) if b=='1'}|{i+1 for i,b in enumerate(R) if b=='1'}
    for n in range(1,10000):
        a=T[2*q+(h in t)]
        assert a is not None
        w,d,q=a
        if w:t.add(h)
        else:t.discard(h)
        h+=d
        if q==4:
            L2=''.join('1' if i in t else '0' for i in range(h-1,min(t)-1,-1)).rstrip('0')
            R2=''.join('1' if i in t else '0' for i in range(h+1,max(t)+1)).rstrip('0')
            return L2,R2,n,int(h in t)
    raise Exception('test bound exceeded')
if __name__=='__main__':
    words=['']+[''.join(w)+'1' for n in range(8) for w in product('01',repeat=n)]
    k=0
    for L in words:
        if not L.startswith('1'):continue
        for R in words:
            a=ret(L,R);b=primitive(L,R)
            assert a==b,(L,R,a,b)
            k+=1
    print('matches',k)

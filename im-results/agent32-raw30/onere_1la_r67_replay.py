"""Exact row-67 primitive replay and parity-run macro regression."""
from itertools import product
T = '1RB0LF1RC0LC0RD1RE1LB1LD1LA0RB---1LD'
def step(z):
    q,l,r=z
    a=T[3*(2*q+(l[0] if l else 0)):][:3]
    assert a!='---', ('hole', z)
    b=int(a[0]); n=ord(a[2])-65
    if a[1]=='R':
        return n, ((r[0] if r else 0), b)+l[1:], r[1:]
    return n,l[1:],(b,)+r
def run(z,n):
    for _ in range(n):
        z=step(z)
    return z
def root(xs):
    return 5,(1,1,1),(0,)+tuple(b for n in xs for b in (1,)*n+(0,))+(1,)
def advance(xs):
    assert all(n>=3 for n in xs) and sum(xs)%2==0
    a=list(xs)+[1]
    k=next(i for i,n in enumerate(a) if n%2)
    p=a[:k]+[a[k]+2]
    p[0]+=1
    s=a[k+1:-1]
    if s:
        s[0]+=1
    else:
        assert k==len(xs)
    y=p+s
    assert all(n>=3 for n in y) and sum(y)==sum(xs)+4
    return y,32+4*sum(a[:k+1])
def check(xs):
    y,c=advance(xs)
    assert run(root(xs),c)==root(y), (xs,y,c)
    return y
if __name__=='__main__':
    assert run((0,(),()),8)==root([])
    count=0
    for length in range(5):
        for xs in product(range(3,8),repeat=length):
            if sum(xs)%2==0:
                check(xs);count+=1
    xs=[]
    for _ in range(2000):
        xs=check(xs)
    print(f'{count} synthetic invariant sections and 2000 reachable returns pass')

"""Independent exact regression for rational parity code and first active seek."""
from random import Random
from itertools import chain, cycle, islice


def wsum(p):
    z=0
    for u in reversed(p):
        z=u-2+2*z
    return z


def rational(p,w,x=0):
    assert w
    h=(1<<len(w))-1
    return (1<<len(p))*wsum(w)-h*(x+wsum(p)),5*h


def parity_bits(n,d):
    while True:
        bit=n&1
        yield bit
        n=(n-d*bit)//2


def first_active(p,w,x=0):
    n,d=rational(p,w,x)
    t=n+d
    if not t:
        return None
    t=abs(t)
    k=(t&-t).bit_length()-1
    prefix=list(islice(chain(p,cycle(w)),k+1))
    y=(x+wsum(prefix)+5*((1<<k)-1))//(1<<(k+1))
    return k,x+sum(prefix)-y


def direct(p,w,x,nsteps):
    a=0
    for i,u in enumerate(islice(chain(p,cycle(w)),nsteps)):
        e=(x+u)&1
        y=(x+u-2+5*e)//2
        a+=x+u-y
        yield e,a if not e else None
        if not e:a=0
        x=y


def main():
    rng=Random(81620261201)
    checks=0
    traps=0
    maxseek=0
    for _ in range(50000):
        p=[rng.randrange(5,500) for i in range(rng.randrange(16))]
        w=[rng.randrange(6,500) for i in range(rng.randrange(1,17))]
        x=rng.randrange(0,1000)
        n,d=rational(p,w,x)
        ref=list(direct(p,w,x,120))
        assert list(islice(parity_bits(n,d),120))==[a for a,b in ref]
        checks+=120
        f=first_active(p,w,x)
        if f is None:
            assert all(a for a,b in ref)
            traps+=1
        else:
            k,v=f
            maxseek=max(maxseek,k)
            prefix=list(direct(p,w,x,k+1))
            assert all(a for a,b in prefix[:-1]) and prefix[-1]==(0,v)
    for m in range(6,1000):
        assert first_active([], [m], m+3) is None
        assert first_active([], [m], m-2)==(0,m)
    # Prepared exceptionally long odd prefix, with exact finite first seek.
    # Constant mass m, initial x=m+3+2^k. All-odd fixed point m+3 plus
    # an excess divisible by 2^k, hence exactly k odd phases before even.
    for k in [0,1,7,128,4096]:
        m=64;x=m+3+(1<<k)
        f=first_active([], [m], x)
        assert f[0]==k
        prefix=list(direct([], [m], x,k+1))
        assert all(a for a,b in prefix[:-1]) and prefix[-1]==(0,f[1])
    print(f'{checks} parity bits, 50000 random first-seek tests; random traps={traps}; max random odd run={maxseek}; 994 exact silent and 994 all-pass states; prepared odd prefix 4096')
    assert first_active([25,18,75],[64])==(1,28)


if __name__=='__main__':main()

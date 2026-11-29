"""Synthetic exact regression for the three-odd signed-precision theorem."""
from collections import Counter

def v2(n):
    assert n != 0
    return (abs(n) & -abs(n)).bit_length() - 1

def G(k):
    return (8 << k) - 2*k - 3

def level(x):
    k = max(0, x.bit_length()-4)
    while G(k+1) <= x: k += 1
    while G(k) > x: k -= 1
    return k

def odd(k, D0):
    m = v2(D0)
    D = D0 >> m
    if D < 2*k+7: return None
    P = (8 << k) + k + (5-D)//2
    assert (6 << k)+1 <= P <= (8 << k)-1
    t = v2(P)
    x = 3**(t+1) * (P >> t)
    L = level(x)
    assert L > k
    return m, t, x, L, ((16 << L)+2*L+5-x)//2

def fatal(x, L):
    if x == G(L): return "direct"
    v = 2*L+5
    z, rem = divmod((16 << L)+v-x, v)
    if rem == 0 and z >= 4 and z & (z-1) == 0: return "even"
    return None

def step_rep(k, a, C, b, step):
    m,t,x,L,D0 = step
    v = 2*k+5
    assert C%6 == 3 and b%6 == 3
    if b == v:
        R = (1 << (k+4-a))-C
        assert m == a-1
        c = (v-R)//2
        assert c < 0 and v2(c) == t
        ap = k+3-t
        Cp = 3**(t+1)
        bp = Cp*(c >> t)
        kind = "primary"
    else:
        w = m+1
        T = ((1 << w)-1)*v+b
        if T == 0: return None, "secondary"
        h = m+t+2
        if h >= a: return None, "lost"
        assert T % (1 << h) == 0
        ap = a-h
        Cp = 3**(t+1)*(((1 << w)-1)*(1 << (k+4-a))+C)
        bp = 3**(t+1)*(T >> h)
        kind = "ordinary"
    assert x == (Cp << ap)+bp and Cp%6 == 3 and bp%6 == 3
    assert ap <= L+3
    return (ap,Cp,bp), kind

def broad():
    stats = Counter()
    for J in range(512,1025):
        for delta in range(J+3,2*J+5):
            first = odd(J,(4 << J)+delta)
            if first is None: continue
            m,s,x,K,D = first
            e = delta >> m
            c = J+(5-e)//2
            a = J+1-m-s
            C = 3**(s+1)*((1 << (m+2))-1)
            b = 3**(s+1)*(c >> s)
            assert x == (C << a)+b
            assert not fatal(x,K)
            stats["first"] += 1
            for i in range(2,4):
                nxt = odd(K,D)
                if nxt is None: break
                rep,kind = step_rep(K,a,C,b,nxt)
                stats[f"{i}:{kind}"] += 1
                assert rep is not None, (J,delta,i,kind)
                _,_,x,L,D = nxt
                assert not fatal(x,L), (J,delta,i)
                a,C,b = rep
                K = L
    print(stats)

def resonant():
    for s in range(1,13):
        A = 3**(s+1)
        K = (A-5)//2
        for J in range(max(128,K-s-2),K):
            delta = 2*J+5-(1 << (s+1))
            if not J+3 <= delta <= 2*J+4: continue
            first = odd(J,(4 << J)+delta)
            if not first: continue
            m,t,x,L,D = first
            if (m,t,L) != (0,s,K): continue
            a = J+1-s
            C = 3*A
            b = A
            assert x == (C << a)+b
            nxt = odd(L,D)
            if not nxt: continue
            rep,kind = step_rep(L,a,C,b,nxt)
            assert kind == "primary" and rep is not None
            _,_,x2,L2,D2 = nxt
            nxt3 = odd(L2,D2)
            if not nxt3: continue
            rep3,kind3 = step_rep(L2,*rep,nxt3)
            assert rep3 is not None and not fatal(nxt3[2],nxt3[3])
            print("resonant",s,J,K,kind3,"signed b2",rep[2],"b3",rep3[2])

if __name__ == "__main__":
    broad()
    resonant()

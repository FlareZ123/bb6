"""Deterministic cross-checks against direct integer arithmetic."""
from random import Random
from affine_inverse_cover import History, sparse_sign

rng = Random(46)
for _ in range(10000):
    terms = [(rng.randrange(-100000, 100001), rng.randrange(100)) for _ in range(rng.randrange(1, 12))]
    exact = sum(c << e for c,e in terms)
    assert sparse_sign(terms) == (exact > 0) - (exact < 0)

def direct_b(h):
    A = 1 << h.a
    P = (pow(A, 2*h.r) - h.N) // (A+3)
    b2, rem = divmod((P*A << h.x) + h.d, 2*h.L)
    assert rem == 0
    return b2

def direct_edge(b,m):
    beta = (3 << (m-1)) + m + 2
    return b >= beta and (b-beta) % ((1<<m)+3) == 0

checked=0
for r in range(1,5):
    pending=[History(r)]
    seen=set()
    while pending:
        h=pending.pop()
        if h in seen:
            continue
        seen.add(h)
        b=direct_b(h)
        exact=[m for m in range(1,h.M+1) if direct_edge(b,m)]
        checked+=h.M
        actual=list(h.parents())
        assert [m for m,_ in actual]==exact, (r,h.x,exact)
        for m,child in actual:
            q=(b-(3<<(m-1))-m-2)//((1<<m)+3)
            assert direct_b(child)==(2*q+3)<<(m-1)
            assert child.compare(direct_b(child))==0
        pending.extend(child for _,child in actual)
    print(f"r={r}: {len(seen)} genuine histories checked")
print(f"Passed 10000 sparse-sign tests and {checked} direct inverse index checks.")

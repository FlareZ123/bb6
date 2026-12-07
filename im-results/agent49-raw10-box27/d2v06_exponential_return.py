"""Diagnostic only: exact return candidates for D2/6 E1=7.
The left stack includes the scanned symbol, both stacks are nearest-first.
Integer stacks discard far-edge zeros; this preserves blank-tail semantics.
No finite sample establishes the proposed universal recurrence.
"""
ROW = (8,21,11,6,13,13,2,19,3,7,17,0)
P, Q = "1100110", "1110"
def encode(w): return int(w[::-1],2) if w else 0
def front(k,m): return (2,0,encode(P*k+Q*m+P+"1"))
def step(q,l,r):
    a=ROW[2*q+(l&1)]
    if not a: raise RuntimeError("halt")
    n=a-1
    w=(n>>1)&1
    if n&1: return (n>>2,((l>>1)<<2)|(w<<1)|(r&1),r>>1)
    return (n>>2,l>>1,(r<<1)|w)
def cost(k,m): return 13*4**(k-1)+191*2**(k-1)-13+13*2**k*m
def check(k,m):
    z=front(k,m)
    n=cost(k,m)
    for i in range(1,n+1):
        z=step(*z)
        if z[:2]==(2,0):
            assert i==n,(k,m,i,n)
            assert z==front(k+1,m+2**(k-1)),(k,m,z)
            return
    raise AssertionError((k,m,z))
if __name__=="__main__":
    z=(0,0,0)
    for _ in range(244): z=step(*z)
    assert z==front(2,1),z
    for k in range(1,8):
        for m in (0,1,3,7): check(k,m)
    print("28 exact recurrence samples and 244-step blank entry accepted")

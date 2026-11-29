"""Exact finite closure for bounded pending streaks in the F368 grammar.

Uses the existing compressed grammar evaluator. No assumption about the
authentic blank-start phase stream is made.
"""
from collections import deque
from itertools import groupby
from functools import lru_cache
from f368_short_hazard import ev, split, div_x

def step(s,p):
    t = split(ev(2 if p else 0,s))
    return None if t is None else t[1]

def close(cap):
    """Explore clean-boundary states, checking every P^k D (0 <= k <= cap).
    All prefixes of each block are checked as well. Termination with a finite
    closed set proves the bound for all histories, not just bounded depth."""
    states = {""}
    todo = deque([""])
    parent = {"": ""}
    while todo:
        s = todo.popleft()
        w = s
        for k in range(cap+1):
            d = step(w,0)
            if d is None:
                return None, parent[s]+"1"*k+"0"
            if d not in states:
                states.add(d)
                todo.append(d)
                parent[d] = parent[s]+"1"*k+"0"
            if k < cap:
                w = step(w,1)
                if w is None:
                    return None, parent[s]+"1"*(k+1)
    return states,None

def check_closed(states, cap):
    """Independent verification of the finite set, with no search assumptions."""
    assert "" in states
    for s in states:
        w=s
        for k in range(cap+1):
            assert step(w,0) in states
            if k<cap:
                w=step(w,1)
                assert w is not None

def pack(w):
    return sum(("UVBCb".index(x)+1)<<(3*i) for i,x in enumerate(w))

def realize(path):
    """Construct the unique degree < len(path) phase-cylinder representative."""
    P=z=E=0
    Xpow=1
    s=""
    for j,b in enumerate(path):
        p=int(b)
        if 1-z.bit_count()%2 != p:
            P ^= Xpow
            z ^= 1<<E
        assert 1-z.bit_count()%2 == p
        r=split(ev(2 if p else 0,s))
        if r is None:
            assert j == len(path)-1
            break
        v,s=r
        m=len(v)
        value=int(v.replace("U","0").replace("V","1"),2) if v else 0
        z=(div_x(z if p else (z<<1)^1)<<m)^value
        E+=m+1-p
        Xpow ^= Xpow<<1
    return P

def main():
    for cap,count in [(28,52),(64,156),(302,457)]:
        states,hazard=close(cap)
        assert hazard is None and len(states)==count,(cap,len(states) if states else None,hazard)
        check_closed(states,cap)
        print("closed",cap,len(states),"maxlen",max(map(len,states)))
    path="1110"+"1"*222+"0"+"1"*303+"0"
    s=""
    for j,b in enumerate(path):
        s=step(s,int(b))
        if s is None:
            assert j==len(path)-1
            break
    assert s is None and len(path)==531
    assert max(len(list(g)) for b,g in groupby(path) if b=="1")==303
    print("fatal",len(path),"max pending run",303,"P0",hex(realize(path)))

if __name__=="__main__":
    main()

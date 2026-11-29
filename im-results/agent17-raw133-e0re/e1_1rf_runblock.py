"""Finite exact run-block certificate for Raw133 E0=0RE/E1=1RF growth leaf.
Python 3.10+, standard library only. Discovery is followed by a full graph
closure audit and arbitrary-tail literal replay; no trajectory cutoff is used.
"""
from collections import defaultdict, deque

TABLE = "1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA"
RULES = [TABLE[i:i+3] for i in range(0, 36, 3)]
DEPTH = (2, 3)
CAP = 20  # hard discovery guard, never a saturation/rounding operation

def macro(m, r):
    """Return left replacement (tokens), right replacement, primitive cost.
    r contains first one or two right blocks; retain any opaque suffix."""
    if not r:
        return (), ((m+1, 4),), 11+m
    (z,a), *tail = r
    assert z > 0 and a > 0 and a % 4 == 0
    if z == 1:
        return (), ((m+2,a), *tail), 5+m
    if z == 2:
        out = ((tail[0][0]+1,tail[0][1]),) if tail else ()
        return (0,m+a), out, 5*a-5
    if z == 3:
        assert not tail or tail[0][0] >= 2, ("zero-gap",m,r)
        out = ((tail[0][0]-1,tail[0][1]),) if tail else ()
        return (0,0,m+a+2), out, 5*a+2
    if z == 4:
        return (), ((m+1,a+4), *tail), 11+m
    return (), ((m+1,4),(z-4,a), *tail), 11+m

def word(d, tokens, opaque=False):
    s = "".join("1"*t+"0" if d == 0 else "0"*t[0]+"1"*t[1]
                for t in tokens)
    return s+"?" if opaque else s.rstrip("0")

def replay(m,r,lo,ro,lp,rp,cost):
    """The '?' sentinel is an arbitrary unchanged nonempty stack suffix.
    Any read crossing it fails. Trailing zeros are actual infinite blank."""
    L = word(0,(m,),lo)
    R = word(1,r,ro)
    q, a = 0, "0"
    for _ in range(cost):
        tr = RULES[2*q+int(a)]
        assert tr != "---", ("undefined transition",m,r)
        b, direction, qname = tr
        q = ord(qname)-ord("A")
        if direction == "R":
            L = (b+L).rstrip("0")
            a,R = (R[0],R[1:]) if R else ("0","")
        else:
            R = (b+R).rstrip("0")
            a,L = (L[0],L[1:]) if L else ("0","")
        assert a != "?", ("opaque tail read",m,r)
    assert (q,a,L,R) == (0,"0",word(0,lp,lo),word(1,rp,ro)), (
        "literal replay mismatch",m,r,lo,ro,q,a,L,R,lp,rp,cost)

class Graph:
    def __init__(self):
        self.desc = [[()],[()]]
        self.ids = [{():0},{():0}]
        self.edges = [defaultdict(set),defaultdict(set)]
        self.watch = [defaultdict(set),defaultdict(set)]
        for e in self.edges: e[0].add((None,0))
        self.live = {(0,0)}
        self.todo = deque([(0,0)])
        self.pending = {(0,0)}
        self.current = None
    def enqueue(self,p,dirty=False):
        if p not in self.live:
            self.live.add(p)
            assert len(self.live) <= 100000
            dirty = True
        if dirty and p not in self.pending:
            self.pending.add(p)
            self.todo.append(p)
    def push(self,d,t,pre,discover):
        if d == 0 and t == 0 and pre == 0: return 0
        assert (t < CAP if d == 0 else max(t) < CAP)
        key = (t,)+self.desc[d][pre][:DEPTH[d]-1]
        if key not in self.ids[d]:
            assert discover
            self.ids[d][key] = len(self.desc[d])
            self.desc[d].append(key)
        i = self.ids[d][key]
        edge = (t,pre)
        if edge not in self.edges[d][i]:
            assert discover
            self.edges[d][i].add(edge)
            for p in sorted(self.watch[d][i]): self.enqueue(p,True)
        return i
    def prepend(self,d,ts,pre,discover):
        for t in reversed(ts): pre = self.push(d,t,pre,discover)
        return pre
    def pop(self,d,i,discover):
        if discover: self.watch[d][i].add(self.current)
        es = self.edges[d][i]
        assert es
        return sorted(es)
    def cases(self,l,r,discover):
        for m,lt in self.pop(0,l,discover):
            for t,rt in self.pop(1,r,discover):
                if t is None:
                    yield m or 0,lt,(),0
                elif t[0] in (2,3):
                    for u,ut in self.pop(1,rt,discover):
                        yield m or 0,lt,(t,) if u is None else (t,u),ut
                else:
                    yield m or 0,lt,(t,),rt
    def run(self):
        while self.todo:
            p = self.todo.popleft()
            self.pending.remove(p)
            self.current = p
            for m,lt,r,rt in self.cases(*p,True):
                lp,rp,_ = macro(m,r)
                self.enqueue((self.prepend(0,lp,lt,True),
                              self.prepend(1,rp,rt,True)))
    def audit(self):
        assert (0,0) in self.live
        for d in range(2):
            assert self.edges[d][0] == {(None,0)}
            seen = set()
            for i in range(1,len(self.desc[d])):
                for t,pre in self.edges[d][i]:
                    assert t is not None and 0 <= pre < len(self.desc[d])
                    assert (t,pre) not in seen
                    seen.add((t,pre))
                    assert self.desc[d][i] == (t,)+self.desc[d][pre][:DEPTH[d]-1]
                    if d == 0: assert t == 0 or t >= 4 and t%2 == 0
                    else: assert t[0] > 0 and t[1] > 0 and t[1]%4 == 0
        cases = 0
        replays = set()
        for p in sorted(self.live):
            for m,lt,r,rt in self.cases(*p,False):
                lp,rp,cost = macro(m,r)
                out = (self.prepend(0,lp,lt,False),
                       self.prepend(1,rp,rt,False))
                assert out in self.live
                k = (m,r,lt!=0,rt!=0,lp,rp,cost)
                if k not in replays:
                    replay(*k)
                    replays.add(k)
                cases += 1
        return cases,len(replays),max(x[-1] for x in replays)

if __name__ == "__main__":
    g = Graph()
    g.run()
    print("states",list(map(len,g.desc)),"live",len(g.live))
    print("cases, distinct literal replays, max primitive cost:",g.audit())
    print("left alphabet",sorted({t for es in g.edges[0].values() for t,_ in es if t is not None}))
    print("right alphabet",sorted({t for es in g.edges[1].values() for t,_ in es if t is not None}))

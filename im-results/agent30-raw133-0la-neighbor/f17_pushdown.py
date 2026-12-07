#!/usr/bin/env python3
"""Asymmetric exact-stack saturation -> ordinary finite BiDFA certificates.

Discovery is UNTRUSTED. The final DFA pair is independently replayed by
emit_radix.witness and every abstract transition is kernel-checked by
RadixBiDFA. No finite concrete trajectory or SAT result is used as proof.

The left stack summary is the last k bits read far-to-near; only observed
abstract push edges are enabled as inverse pops. The right stack is kept
exact as a saturated pushdown P-automaton. The right language is then
determinized in reverse, yielding a second deterministic stack summary.
"""
from collections import defaultdict, deque
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CASES = {
    0: ("1RB0LF1RC---0RD1RE1LE0RC0LA0RA0LA1LF", 18, (141,210,1626,416)),
    5: ("1RB0LF1RC---0RD1LD1LE0RE0LA0RA1LE1LF", 14, (206,110,4260,382)),
}

class Summary:
    def __init__(self, push, zero):
        self.push_key = push
        self.keys = [zero]
        self.ids = {zero: 0}
        self.cache = {}
    def push(self, s, b):
        if (s,b) not in self.cache:
            k = self.push_key(self.keys[s], b)
            if k not in self.ids:
                self.ids[k] = len(self.keys)
                self.keys.append(k)
            self.cache[s,b] = self.ids[k]
        return self.cache[s,b]
    def delta(self):
        return [self.cache.get((s,b),0) for s in range(len(self.keys)) for b in range(2)]

def window(k):
    return Summary(lambda v,b: ((v<<1)|b)&((1<<k)-1),0)

def parse(table):
    assert len(table)==36
    return [None if x=="---" else (int(x[0]),x[1]=="R",ord(x[2])-65)
            for x in (table[i:i+3] for i in range(0,36,3))]

def saturate(table, left, cap=1000000):
    """Finite control (q,read,left-summary), exact right stack with $=2.

    Each NFA edge p --b--> v represents a language of suffixes at v.
    A right move pops b and pushes to the abstract left; a left move
    pushes onto the exact right and pops via learned inverse left edges.
    Epsilon predecessors receive every current and future labelled edge.
    """
    moves = parse(table)
    nodes=[]; ids={}; edges=[]; eps=[]; epred=[]; events=deque()
    inv=defaultdict(set,{0:{(0,0)}}); wait=defaultdict(list)
    def node(k):
        if k not in ids:
            ids[k]=len(nodes); nodes.append(k)
            edges.append([set(),set(),set()]); eps.append(set()); epred.append(set())
        return ids[k]
    def control(q,a,s):
        return node(("C",q,a,s))
    def add(p,b,v):
        todo=[p]
        while todo:
            u=todo.pop()
            if v in edges[u][b]:
                continue
            edges[u][b].add(v)
            if nodes[u][0]=="C":
                events.append((u,b,v))
            todo.extend(sorted(epred[u]))
    def epsilon(p,v):
        if p==v or v in eps[p]:
            return
        eps[p].add(v); epred[v].add(p)
        for b in range(3):
            for z in sorted(edges[v][b]):
                add(p,b,z)
    def left_pop(event,b,k):
        p,x,v=event
        _,q,a,s=nodes[p]
        w,_,nq=moves[2*q+a]
        d=control(nq,b,k); u=node(("P",nq,b,k,w))
        add(u,x,v); add(d,w,u)
    def left_push(s,w):
        k=left.push(s,w)
        if (w,s) not in inv[k]:
            inv[k].add((w,s))
            for e in wait[k]:
                left_pop(e,w,s)
        return k
    final=node(("F",))
    start=control(0,0,0)
    add(start,2,final)
    n=0
    while events:
        n+=1
        if n>cap:
            raise RuntimeError("saturation cap (unknown)")
        p,x,v=events.popleft()
        _,q,a,s=nodes[p]
        mv=moves[2*q+a]
        if mv is None:
            raise RuntimeError("abstract hole (unknown)")
        w,d,nq=mv
        if d:
            k=left_push(s,w)
            p2=control(nq,0 if x==2 else x,k)
            if x==2:
                add(p2,2,v)
            else:
                epsilon(p2,v)
        else:
            e=(p,x,v)
            wait[s].append(e)
            for b,k in sorted(inv[s]):
                left_pop(e,b,k)
    return edges,final

def reverse_determinize(edges, final):
    # State is the set of NFA nodes accepting the entire exact right stack.
    # A finite stack's bottom is represented by the special $ edge.
    rev=[[0]*len(edges) for _ in range(2)]
    for p,es in enumerate(edges):
        for b in range(2):
            for v in es[b]:
                rev[b][v]|=1<<p
    init=sum(1<<p for p,es in enumerate(edges) if final in es[2])
    def push(mask,b):
        new=0
        while mask:
            i=(mask&-mask).bit_length()-1
            mask&=mask-1
            new|=rev[b][i]
        return new
    return Summary(push,init)

def pair_closure(table,left,right,cap=3000000):
    """Discover the finite FAR reachable control/summary states and push edges."""
    M=parse(table); D=[left,right]
    E=[defaultdict(set,{0:{(0,0)}}) for _ in D]
    wait=[defaultdict(list) for _ in D]
    seen=set(); todo=deque()
    def add(q,a,l,r):
        z=(q,a,l,r)
        if z not in seen:
            seen.add(z); todo.append(z)
    def pop(z,side,b,k):
        q,a,l,r=z
        w,d,nq=M[2*q+a]
        if side==1:
            add(nq,b,D[0].push(l,w),k)
        else:
            add(nq,b,k,D[1].push(r,w))
    def push(side,s,b):
        v=D[side].push(s,b)
        if (b,s) not in E[side][v]:
            E[side][v].add((b,s))
            for z in wait[side][v]:
                pop(z,side,b,s)
        return v
    add(0,0,0,0)
    while todo:
        if len(seen)>cap:
            raise RuntimeError("FAR cap (unknown)")
        z=todo.popleft()
        q,a,l,r=z
        if M[2*q+a] is None:
            raise RuntimeError("abstract hole (unknown)")
        w,d,nq=M[2*q+a]
        i=0 if d else 1; j=1-i
        push(i,(l,r)[i],w)
        s=(l,r)[j]; wait[j][s].append(z)
        for b,k in sorted(E[j][s]):
            pop(z,j,b,k)
    return len(seen),sum(len(v) for e in E for v in e.values())

def discover(table,k):
    edges,final=saturate(table,window(k))
    left=window(k); right=reverse_determinize(edges,final)
    n,e=pair_closure(table,left,right)
    return left.delta(),right.delta(),(len(left.keys),len(right.keys),n,e),len(edges),sum(len(x) for es in edges for x in es)

def main(out):
    sys.path.insert(0,str(HERE.parent/"agent11-raw56-radix"))
    from emit_radix import emit
    out.mkdir(parents=True,exist_ok=True)
    records=[]
    for i,(table,k,expected) in CASES.items():
        dl,dr,counts,nfa,edges=discover(table,k)
        assert counts==expected,(i,counts,expected)
        module=f"F17PushdownR{i}"
        ns=f"BB6.Agent30F17PushdownR{i}"
        assert emit(table,dl,dr,out/(module+".lean"),ns)==counts[2:]
        records.append(dict(row=i,literal=table,left_window=k,nfa_nodes=nfa,nfa_edges=edges,
                            counts=counts,left=dl,right=dr))
        print("F17 PUSHDOWN",i,counts,"NFA",nfa,edges,flush=True)
    (out/"f17-pushdown-witness.json").write_text(json.dumps(records,indent=2)+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]))

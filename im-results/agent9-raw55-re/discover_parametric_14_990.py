#!/usr/bin/env python3
"""Discovery only: marked regular-language saturation for exact B0 and E return systems.
No bounded primitive-step or macro-length truncation enters the closure check.
A successful candidate must still be transported and checked in Lean.
"""
import argparse
import json
from collections import deque

MACHINES = {
    14: ("1RB1RE1RC0LA0RD0RA1LD0RE0LB0LF1LB---", 1, 0),
    990: ("1RB---1RC1RB0RD1RA1LD0RE0RB0LF1LE0LF", 4, None),
}
# (source base, target base, synchronized loop token pairs, terminal pairs)
# None target denotes first query of the missing transition.
FAMILIES = {
    14: [
        ("", "", [], [("a010","10a0"), ("a011","1a10"), ("a100","101a"),
                       ("a101","11a0"), ("a110","11a0"), ("0a00","11a0"),
                       ("a111",None)]),
        ("01","1a",[("1","0")],[("a00","101")]),
    ],
    990: [
        ("a","0",[("1","1"),("010","111")],
         [("000","0b1"),("0010","100a"),("0011","100b"),("011",None)]),
        ("00","a1",[("1","0")],[("b","0")]),
        ("10","b1",[("1","0")],[("b","0")]),
    ],
}
ENTRY = {14: "1a", 990: "10b1"}

def sample(mid, steps, stride):
    m,section,head = MACHINES[mid]
    tab=[None if t=="---" else (int(t[0]),t[1]=="R",ord(t[2])-65)
         for t in (m[i:i+3] for i in range(0,36,3))]
    q=l=r=j=0
    out=[]
    for t in range(steps):
        if q==section and (head is None or r&1==head):
            if j%stride==0:
                out.append((bin(l)[2:] if l else "")+("b" if r&1 else "a")
                           +(bin(r>>1)[2:][::-1] if r>>1 else ""))
            j+=1
        a=tab[2*q+(r&1)]
        if a is None:
            print("actual first hole",t,flush=True)
            break
        w,d,q=a
        if d:l,r=(l<<1)|w,r>>1
        else:l,r=l>>1,((r>>1)<<2)|(w<<1)|(l&1)
    return out+[ENTRY[mid]]

def add(gs,w,k):
    mask=(1<<(2*k))-1
    n=ph=added=0
    for ch in w+"0"*(k-1):
        a="01ab".index(ch)
        n=((n<<2)|a)&mask
        if a>=2:ph=1
        if n not in gs[ph]:
            gs[ph].add(n)
            added+=1
    return added

def graph(gs,k):
    mask=(1<<(2*(k-1)))-1
    ids={(0,0):0}
    states=[(0,0),None];T=[]
    def get(x):
        if x not in ids:ids[x]=len(states);states.append(x)
        return ids[x]
    for i,st in enumerate(states):
        if i==1:T.append([1]*4);continue
        phase,v=st;row=[]
        for a in range(4):
            if a>=2 and phase:row.append(1);continue
            ph=phase or int(a>=2);n=(v<<2)|a
            row.append(get((ph,n&mask)) if n in gs[ph] else 1)
        T.append(row)
    F=set()
    for i,st in enumerate(states):
        if st is None or st[0]==0:continue
        q=i
        for _ in range(k-1):
            q=T[q][0]
            if q==1:break
        else:F.add(i)
    return T,F

def check(T,F,families,limit=500):
    """Complete finite graph check of contextual transduction (unbounded loops).
    Output unsafe witness, or closure counterexamples. Empty/empty means closed.
    """
    P={0:""};queue=deque([0])
    while queue:
        q=queue.popleft()
        for b in range(2):
            r=T[q][b]
            if r not in P:P[r]=P[q]+str(b);queue.append(r)
    inv=[[] for _ in T];rev=[[] for _ in T]
    for i,row in enumerate(T):
        for b in range(2):inv[row[b]].append((i,b))
        for j in row:rev[j].append(i)
    live={i:"" for i in F};q=deque(F)
    while q:
        i=q.popleft()
        for j,b in inv[i]:
            if j not in live:live[j]=str(b)+live[i];q.append(j)
    anylive=set(F);q=deque(F)
    while q:
        for i in rev[q.popleft()]:
            if i not in anylive:anylive.add(i);q.append(i)
    def run(q,w):
        for c in w:q=T[q]["01ab".index(c)]
        return q
    def witness(x,y):
        if x not in live or x==y:return None
        if y not in live:return live[x]
        seen={(x,y)};Q=deque([(x,y,"")])
        while Q:
            x,y,w=Q.popleft()
            if x in F and y not in F:return w
            for b in range(2):
                u,v=T[x][b],T[y][b]
                if u not in live or u==v or (u,v) in seen:continue
                if v not in live:return w+str(b)+live[u]
                seen.add((u,v));Q.append((u,v,w+str(b)))
        return None
    bad=[];cache={}
    for p,pre in P.items():
        for bs,bt,loops,ends in families:
            x,y=run(p,bs),run(p,bt)
            if x not in anylive:continue
            seen={(x,y)};todo=deque([(x,y,bs,bt)])
            while todo:
                x,y,s,t=todo.popleft()
                for es,et in ends:
                    u=run(x,es)
                    if u not in live:continue
                    if et is None:return pre+s+es+live[u],bad
                    v=run(y,et)
                    if (u,v) not in cache:cache[u,v]=witness(u,v)
                    z=cache[u,v]
                    if z is not None:bad.append((pre+s+es+z,pre+t+et+z))
                    if len(bad)>=limit:return None,bad
                for a,b in loops:
                    u,v=run(x,a),run(y,b)
                    if u in anylive and (u,v) not in seen:
                        seen.add((u,v));todo.append((u,v,s+a,t+b))
    return None,bad

def main():
    p=argparse.ArgumentParser()
    p.add_argument("machine",type=int,choices=MACHINES)
    p.add_argument("--width",type=int,default=28)
    p.add_argument("--steps",type=int,default=500000)
    p.add_argument("--stride",type=int,default=30)
    p.add_argument("--rounds",type=int,default=1000)
    p.add_argument("--batch",type=int,default=500)
    p.add_argument("--output",default="parametric-candidate.json")
    args=p.parse_args()
    k=args.width
    gs=[{0},{0}]
    for w in sample(args.machine,args.steps,args.stride):add(gs,w,k)
    for i in range(args.rounds):
        T,F=graph(gs,k)
        # Invariant must contain authentic entry and allow arbitrary blank padding.
        q=0
        for c in ENTRY[args.machine]:q=T[q]["01ab".index(c)]
        assert q in F and T[0][0]==0 and all(T[s][0] in F for s in F)
        u,b=check(T,F,FAMILIES[args.machine],args.batch)
        print(i,len(T),[len(g) for g in gs],len(b),u,flush=True)
        if u is not None:
            print("ABSTRACTION UNSAFE, not a reachable-machine counterexample")
            return
        if not b:
            with open(args.output,"w") as f:json.dump({"machine":args.machine,"T":T,"F":sorted(F)},f)
            print("CLOSED CANDIDATE; requires exact original-source Lean verification")
            return
        if not sum(add(gs,v,k) for _,v in b):
            raise RuntimeError("closure counterexample did not enlarge abstraction")
    print("Round budget reached; no decision")
if __name__=="__main__":main()

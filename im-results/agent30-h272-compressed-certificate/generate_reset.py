#!/usr/bin/env python3
"""Exact reset-interval discovery and untrusted Lean certificate generation.

A discovered interval is reused by binary search; every interval proof
is checked once against H272ResetSweep. No floating ratios or trust in
the generator. Rank = a+b, not b.
"""
import argparse
from bisect import bisect_right, insort
from pathlib import Path
import json
import time

MAP = {
    "D": (3,-1,2,-3), "A": (12,1,0,6), "B": (19,1,0,-3),
    "C": (16,1,0,10), "E": (7,0,0,2), "F": (8,1,0,2),
    "U": (7,0,2,-4), "V": (11,0,2,-8), "W": (13,1,0,7),
    "X": (20,1,0,-2),
}
NEED = {
    "D": [(-1,2,-4)],
    "A": [(1,-1,-6),(0,1,-1),(0,-1,1)],
    "B": [(1,-1,-6),(0,1,-1),(0,-1,1)],
    "C": [(1,-1,-6),(0,1,-3),(0,-1,3)],
    "E": [(1,-1,-6),(0,1,-3),(0,-1,3)],
    "F": [(0,1,-5),(-1,2,-1),(1,-2,1)],
    "U": [(0,1,-5),(1,-2,-1)],
    "V": [(0,1,-5),(1,-2,-1)],
    "W": [(1,-2,2)], "X": [(1,-2,2)],
}

def app(t,p):
    d,x,y,c=t
    s,b=p
    return s+d,x*s+y*b+c

def letter(p):
    s,b=p
    a=s-b
    assert a>=6 and a%2==0 and b>=1
    if b==a+3:return None
    if b>a+3:return "D"
    if b==1:return "A" if a%4==2 else "B"
    if b==3:return "C" if a%4==2 else "E"
    if b%2:
        if b==a+1:return "F"
        return "U" if (a-b+5)%4==2 else "V"
    return "W" if (a-b)%4==2 else "X"

def lint(t):
    return str(t) if t>=0 else f"({t})"
def struct(xs):
    return "⟨"+",".join(lint(x) for x in xs)+"⟩"

MAXR=2**91

class ResetDAG:
    def __init__(self):
        self.entries=[] # (fromA,toA,lo,hi,ds), op, letter count
        self.cache={} # (a, rank % 4) -> sorted (lo,hi,id)
        self.joincache={}
        self.loopcache={}
        self.sweep_hits=0
        self.sweep_misses=0
    def add(self,r,op,c):
        i=len(self.entries)
        self.entries.append((r,op,c))
        return i
    def sweep(self,a,s):
        key=(a,s%4)
        table=self.cache.setdefault(key,[])
        k=bisect_right(table,(s,MAXR+1,len(self.entries)))-1
        if k>=0:
            lo,hi,i=table[k]
            if lo<=s<=hi:
                self.sweep_hits+=1
                r,_,_=self.entries[i]
                return i,r[1],s+r[4]
        self.sweep_misses+=1
        p=(s,s-a)
        m=1
        lo,hi=0,MAXR
        word=[]
        while True:
            l=letter(p)
            if l is None:raise RuntimeError(f"terminal at {p}")
            for f in NEED[l]:
                v=f[0]*p[0]+f[1]*p[1]+f[2]
                assert v>=0
                slope=f[0]+f[1]*m
                if slope>0:lo=max(lo,s-v//slope)
                elif slope<0:hi=min(hi,s+v//(-slope))
            t=MAP[l]
            p=app(t,p);m=t[1]+t[2]*m
            word.append(l)
            z=p[0]-p[1]
            if z in (6,22):break
            if len(word)>1000000:raise RuntimeError("sweep cap")
        lo+= (s-lo)%4
        hi-= (hi-s)%4
        assert lo<=s<=hi
        if m!=1:raise RuntimeError("non-reset affine slope")
        # No overlap between distinct maximal word intervals of the same residue.
        k=bisect_right(table,(lo,MAXR+1,len(self.entries)))
        assert k==0 or table[k-1][1]<lo
        assert k==len(table) or hi<table[k][0]
        i=self.add((a,z,lo,hi,p[0]-s),("sweep","".join(word)),len(word))
        table.insert(k,(lo,hi,i))
        return i,z,p[0]
    def sequence(self,ids):
        if len(ids)==1:return ids[0]
        key=tuple(ids)
        if key in self.joincache:return self.joincache[key]
        k=len(ids)//2
        i=self.sequence(ids[:k]);j=self.sequence(ids[k:])
        r,_,c=self.entries[i]
        q,_,d=self.entries[j]
        a,b,lo,hi,ds=r
        u,v,l2,h2,dt=q
        assert b==u and (lo+ds-l2)%4==0
        t=(a,v,max(lo,l2-ds),min(hi,h2-ds),ds+dt)
        assert t[2]<=t[3]
        k=self.add(t,("seq",i,j),c+d)
        self.joincache[key]=k
        return k
    def repeat(self,i,n):
        if n==1:return i
        key=(i,n)
        if key in self.loopcache:return self.loopcache[key]
        r,_,c=self.entries[i]
        a,b,lo,hi,ds=r
        assert a==b and ds%4==0 and ds>=0
        h=hi-(n-1)*ds
        assert lo<=h
        k=self.add((a,b,lo,h,n*ds),("rep",i,n),n*c)
        self.loopcache[key]=k
        return k

def generate(a,s,target,maxblocks,look=12):
    dag=ResetDAG()
    uses=[];points=[(a,s)]
    t0=time.monotonic()
    for _ in range(maxblocks):
        if s>=target:break
        ids=[]
        c,t=a,s
        lo,hi=0,MAXR
        best=None
        for j in range(look+1):
            i,c1,t1=dag.sweep(c,t)
            r,_,_=dag.entries[i]
            lo=max(lo,r[2]-(t-s));hi=min(hi,r[3]-(t-s))
            ids.append(i)
            c,t=c1,t1
            ds=t-s
            if t>target:break
            n=1
            if c==a and ds%4==0:
                n=max(1,min((target-s)//ds,(hi-s)//ds+1))
            if best is None or s+ds*n>best[3]:
                best=(tuple(ids),n,c,s+ds*n)
            if n>=100:break
        if best is None:break
        ids,n,c,t=best
        i=dag.sequence(ids)
        r,_,count=dag.entries[i]
        assert r[2]<=s<=r[3] and s%4==r[2]%4
        if n>1:assert s+(n-1)*r[4]<=r[3] and a==c
        assert t==s+r[4]*n
        uses.append((i,n))
        a,s=c,t;points.append((a,s))
    # Remove speculative entries. All dependencies are backward references.
    seen=set()
    def mark(i):
        if i in seen:return
        seen.add(i)
        op=dag.entries[i][1]
        if op[0]=="seq":mark(op[1]);mark(op[2])
        elif op[0]=="rep":mark(op[1])
    for i,n in uses:mark(i)
    remap={i:j for j,i in enumerate(sorted(seen))}
    entries=[]
    for i in sorted(seen):
        r,op,c=dag.entries[i]
        if op[0]=="seq":op=("seq",remap[op[1]],remap[op[2]])
        elif op[0]=="rep":op=("rep",remap[op[1]],op[2])
        entries.append((r,op,c))
    uses=[(remap[i],n) for i,n in uses]
    stats=dict(start=points[0],end=points[-1],target=target,blocks=len(uses),
               entries=len(entries),sweeps=sum(op[0]=="sweep" for _,op,_ in entries),
               letters=sum(entries[i][2]*n for i,n in uses),
               sweep_hits=dag.sweep_hits,sweep_misses=dag.sweep_misses,
               elapsed=time.monotonic()-t0)
    return entries,uses,points,stats

def rle(w):
    ops=[]
    i=0
    while i<len(w):
        if w[i]=="D":
            j=i+1
            while j<len(w) and w[j]=="D":j+=1
            ops.append(f".ds {j-i}");i=j
        else:
            ops.append(".one ."+w[i]);i+=1
    return "["+",".join(ops)+"]"

def balanced(ns):
    if len(ns)==1:return ns[0]
    m=len(ns)//2
    return "(rch_trans "+balanced(ns[:m])+" "+balanced(ns[m:])+")"

def emit(entries,uses,points,name,out,shard=200,batch=100):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    def header(f,imports):
        for mod in imports:f.write("import "+mod+"\n")
        f.write(f"namespace {name}\nopen H272Region\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    mods=[]
    for k in range(0,len(entries),shard):
        mod=name+f"Table{k//shard}"
        with (out/(mod+".lean")).open("w") as f:
            header(f,mods[-1:] or ["H272ResetSweep"])
            for i in range(k,min(k+shard,len(entries))):
                r,op,c=entries[i]
                f.write(f"def s{i} : ResetSummary := {struct(r)}\n")
                if op[0]=="sweep":
                    proof=f"sweep_sound (w := {rle(op[1])}) (by decide +kernel)"
                elif op[0]=="seq":
                    proof=f"reset_join_sound good{op[1]} good{op[2]} (by decide +kernel)"
                else:
                    proof=f"reset_loop_sound (n := {op[2]}) good{op[1]} (by decide +kernel)"
                f.write(f"theorem good{i} : s{i}.Sound := {proof}\n")
            f.write(f"#print axioms good{i}\nend {name}\n")
        mods.append(mod)
    parts=[]
    for k in range(0,len(uses),batch):
        part=name+f"Part{k//batch}"
        parts.append(part)
        with (out/(part+".lean")).open("w") as f:
            header(f,mods[-1:])
            names=[]
            for i in range(k,min(k+batch,len(uses))):
                idx,n=uses[i]
                a,s=points[i];b,t=points[i+1]
                f.write(f"theorem step{i} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := reset_use_sound (n := {n}) good{idx} (by decide +kernel)\n")
                names.append(f"step{i}")
            a,s=points[k];b,t=points[k+len(names)]
            f.write(f"theorem path{k//batch} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced(names)}\n#print axioms path{k//batch}\nend {name}\n")
    with (out/(name+".lean")).open("w") as f:
        header(f,parts)
        a,s=points[0];b,t=points[-1]
        f.write(f"theorem checkedPath : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced([f'path{i}' for i in range(len(parts))])}\n#print axioms checkedPath\nend {name}\n")
    return mods+parts+[name]


def emit_compact(entries,uses,points,name,out,shard=100,batch=100):
    """Only sweep proofs are materialized; phase proofs use short lists."""
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    def header(f,imports):
        for mod in imports:f.write("import "+mod+"\n")
        f.write(f"namespace {name}\nopen H272Region\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    sweeps=[i for i,(r,op,c) in enumerate(entries) if op[0]=="sweep"]
    mods=[]
    for k in range(0,len(sweeps),shard):
        mod=name+f"Table{k//shard}"
        with (out/(mod+".lean")).open("w") as f:
            header(f,mods[-1:] or ["H272ResetPhase"])
            for i in sweeps[k:k+shard]:
                r,op,c=entries[i]
                f.write(f"def s{i} : ResetSummary := {struct(r)}\n")
                f.write(f"theorem good{i} : s{i}.Sound := sweep_sound (w := {rle(op[1])}) (by decide +kernel)\n")
            f.write(f"#print axioms good{i}\nend {name}\n")
        mods.append(mod)
    def flatten(i):
        r,op,c=entries[i]
        if op[0]=="sweep":return [i]
        if op[0]=="seq":return flatten(op[1])+flatten(op[2])
        raise ValueError("expected flat phase sequence")
    parts=[]
    for k in range(0,len(uses),batch):
        part=name+f"Part{k//batch}"
        parts.append(part)
        with (out/(part+".lean")).open("w") as f:
            header(f,mods[-1:])
            names=[]
            for i in range(k,min(k+batch,len(uses))):
                idx,n=uses[i]
                a,s=points[i];b,t=points[i+1]
                ids=flatten(idx)
                r,_,_=entries[idx]
                proof="all_nil"
                for j in reversed(ids):proof=f"(all_cons good{j} {proof})"
                f.write(f"theorem step{i} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := phase_use_sound (r := {struct(r)}) (n := {n}) {proof} (by decide +kernel) (by decide +kernel)\n")
                names.append(f"step{i}")
            a,s=points[k];b,t=points[k+len(names)]
            f.write(f"theorem path{k//batch} : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced(names)}\n#print axioms path{k//batch}\nend {name}\n")
    with (out/(name+".lean")).open("w") as f:
        header(f,parts)
        a,s=points[0];b,t=points[-1]
        f.write(f"theorem checkedPath : Rch (resetPoint {a} {s}) (resetPoint {b} {t}) := {balanced([f'path{i}' for i in range(len(parts))])}\n#print axioms checkedPath\nend {name}\n")
    return mods+parts+[name]

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("a",type=int)
    ap.add_argument("b",type=int)
    ap.add_argument("target",type=int)
    ap.add_argument("blocks",type=int)
    ap.add_argument("name")
    ap.add_argument("out")
    ap.add_argument("--look",type=int,default=12)
    ap.add_argument("--shard",type=int,default=200)
    ap.add_argument("--batch",type=int,default=100)
    ap.add_argument("--compact",action="store_true")
    args=ap.parse_args()
    e,u,p,m=generate(args.a,args.a+args.b,args.target,args.blocks,args.look)
    print(json.dumps(m))
    if u:print("modules",(emit_compact if args.compact else emit)(e,u,p,args.name,args.out,args.shard,args.batch))

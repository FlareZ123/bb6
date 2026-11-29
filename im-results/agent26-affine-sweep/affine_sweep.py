"""Residue-closed affine sweep synthesis for current BB6 holdouts.

Concrete traces suggest candidate families. Every accepted branch requires an
exact symbolic zipper path, and the generated Lean proof closes all reachable
residue classes. Neither finite traces nor sample agreement prove nonhalting.
"""
from collections import defaultdict, deque
from pathlib import Path
from math import gcd
import argparse, json, re, signal, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent49-raw10-box27"))
import sweep_synth as s

def row_of(machine):
    slots = re.findall(r"[01][LR][A-F]|---", machine)
    assert len(slots) == 12
    return tuple(0 if m == "---" else 1 + 4*(ord(m[2])-65) + 2*int(m[0]) + (m[1]=="R") for m in slots)

def insertions(y,x,z,g,n1,n2,blocks,limit=8):
    """Exact family fitting y=C(0), x=C(n1), z=C(n2)."""
    out = 0
    def rec(i,yp,xp,zp,used,fs,bs):
        nonlocal out
        if out >= limit:
            return
        if i == blocks:
            if used == g and x[xp:] == y[yp:] == z[zp:]:
                t = s.Tape(tuple(fs+[y[yp:]]),tuple(bs))
                assert t.at(n1)==x and t.at(n2)==z
                out += 1
                yield t
            return
        for q in range(yp,len(y)+1):
            F=y[yp:q]
            if x[xp:xp+len(F)]!=F or z[zp:zp+len(F)]!=F:
                break
            xq=xp+len(F); zq=zp+len(F)
            for d in range(1,g-used-(blocks-i-1)+1):
                B=x[xq:xq+d]
                if len(B)!=d:
                    break
                if x[xq:xq+n1*d]!=B*n1 or z[zq:zq+n2*d]!=B*n2:
                    continue
                yield from rec(i+1,q,xq+n1*d,zq+n2*d,used+d,fs+[F],bs+[B])
    yield from rec(0,0,0,0,0,[],[])

def families(trace, maxblocks=2, cap=100):
    seen=defaultdict(lambda:deque(maxlen=18)); emitted=set(); out=[]
    for t,c in enumerate(trace):
        for side in (0,1):
            src,dst=(c.l,c.r) if side==0 else (c.r,c.l)
            z=src.fixed[0]; other=dst.fixed[0]
            if len(other)>10 or len(z)>200:
                continue
            key=(side,c.q,other); old=seen[key]
            for t1,x in reversed(old):
                if len(z)<=len(x):
                    continue
                for t0,y in reversed(old):
                    if t0>=t1 or len(y)>100 or t1-t0>2000:
                        continue
                    d1=len(x)-len(y); d2=len(z)-len(y)
                    if not 1<=d1<=48 or d2<=d1:
                        continue
                    g0=gcd(d1,d2)
                    for g in range(min(g0,24),0,-1):
                        if g0%g:
                            continue
                        n1,n2=d1//g,d2//g
                        for blocks in range(1,min(maxblocks,g)+1):
                            for a in insertions(y,x,z,g,n1,n2,blocks):
                                b=s.Tape.plain(other)
                                f=s.Config(c.q,a,b) if side==0 else s.Config(c.q,b,a)
                                if f in emitted:
                                    continue
                                emitted.add(f); out.append((t0,f))
                                if len(out)>=cap:
                                    return out
            old.append((t,z))
    return out

def group_tape(t,a,b):
    """Represent t(a*k+b) as a Tape in the single symbolic variable k."""
    if a==0:
        return s.Tape.plain(t.at(b))
    return s.Tape(tuple(f+w*b for f,w in zip(t.fixed,t.blocks))+(t.fixed[-1],),
                  tuple(w*a for w in t.blocks))

def group(f,a,b):
    return s.Config(f.q,group_tape(f.l,a,b),group_tape(f.r,a,b))

def sample_return(row,f,n,cap):
    q,l,r=f.at(n)
    c=s.Config(q,s.Tape.plain(l),s.Tape.plain(r))
    base=sum(map(len,f.l.fixed+f.r.fixed))
    stride=sum(map(len,f.l.blocks+f.r.blocks))
    assert stride>0
    for t in range(1,cap+1):
        c=s.step(row,c)
        if c is None:
            return None
        if c.q!=f.q:
            continue
        delta=len(c.l.fixed[0])+len(c.r.fixed[0])-base
        if delta<0 or delta%stride:
            continue
        j=delta//stride
        if c.at(0)==f.at(j):
            return t,j
    return None

def symbolic_path(row,start,target,base,slope,maxnodes=10000):
    todo=deque([(start,0,0,())]); seen={(start,0,0)}
    while todo and len(seen)<maxnodes:
        c,a,b,path=todo.popleft()
        if a==base and b==slope and s.equivalent(c,target):
            return path,c
        def add(d,da,db,op):
            if d is None or a+da>base or b+db>slope:
                return
            key=(d,a+da,b+db)
            if key not in seen:
                seen.add(key)
                todo.append((d,a+da,b+db,path+((c,d,op),)))
        for d,op in s.macros(row,c,16,100):
            add(d,0,op[1],op)
        add(s.step(row,c),1,0,("step",1))
    return None

def close_family(row,f,qmax=12,return_cap=6000,nodes=10000):
    samples={}
    def sample(n):
        if n not in samples:
            samples[n]=sample_return(row,f,n,return_cap)
        return samples[n]
    if sample(0) is None:
        return None
    for q in range(1,qmax+1):
        branches={}; required={0}; pending=[0]
        while pending:
            r=pending.pop()
            triples=[sample(r+j*q) for j in range(3)]
            if any(x is None for x in triples):
                break
            (t0,b),(t1,m1),(t2,m2)=triples
            a=m1-b; slope=t1-t0
            if a<0 or b>200 or slope<0 or t2!=t0+2*slope or m2!=b+2*a:
                break
            x,y=group(f,q,r),group(f,a,b)
            found=symbolic_path(row,x,y,t0,slope,nodes)
            if found is None:
                break
            path,end=found
            branches[r]=(t0,slope,a,b,path,end,x,y)
            nxt={(a*k+b)%q for k in range(q)}
            pending.extend(sorted(nxt-required)); required|=nxt
        if not pending and set(branches)==required:
            return q,branches
    return None

def solve(row,trace_steps=6000,maxblocks=2,family_cap=100,qmax=12,return_cap=6000,nodes=10000):
    tr=s.trace(row,trace_steps)
    if len(tr)<=trace_steps:
        return None,0,"finite halt (not source-certified)"
    cand=families(tr,maxblocks,family_cap)
    for entry,f in cand:
        result=close_family(row,f,qmax,return_cap,nodes)
        if result:
            q,branches=result
            return (entry,f,q,branches),len(cand),"symbolically closed"
    return None,len(cand),"unresolved"

def emit_branch(r,q,data):
    base,slope,a,b,path,end,x,y=data
    name=f"B{r}"
    out=f"namespace {name}\n"
    ops=[]
    for u,v,op in path:
        if op[0]=="step" and ops and ops[-1][2][0]=="step":
            start,_,prev=ops[-1]
            ops[-1]=(start,v,("step",prev[1]+1))
        else:
            ops.append((u,v,op))
    for j,(u,v,op) in enumerate(ops):
        if op[0]=="step":
            continue
        side,t,dp,sp,I,O,L,R=op
        lp,rp=(sp,dp) if side=="L" else (dp,sp)
        lhs=f'⟨{u.q},{s.word(lp)}++'+(f'{s.word(I)}++L' if side=='L' else 'L')+f',{s.word(rp)}++'+(f'{s.word(I)}++R' if side=='R' else 'R')+'⟩'
        rhs=f'⟨{u.q},{s.word(lp)}++'+(f'{s.word(O)}++L' if side=='R' else 'L')+f',{s.word(rp)}++'+(f'{s.word(O)}++R' if side=='L' else 'R')+'⟩'
        out+=f"theorem atom{j} (L R : List Bool) : run0 p {t} {lhs} = some {rhs} := by rfl\n"
    out+=s.alignment("alignL",end.l,y.l)+s.alignment("alignR",end.r,y.r)
    out+=f"theorem raw (k : Nat) : run0 p ({base}+{slope}*k) {s.conf(x)} = some {s.conf(y)} := by\n"
    times=[]
    for j,(u,v,op) in enumerate(ops):
        if op[0]=="step":
            t=op[1]; times.append(str(t))
            out+=f"  have h{j} : run0 p {t} {s.conf(u)} = some {s.conf(v)} := by rfl\n"
        else:
            side,t,dp,sp,I,O,L,R=op
            lp,rp=(sp,dp) if side=="L" else (dp,sp)
            tailL,tailR=(R,L) if side=="L" else (L,R)
            times.append(f"{t}*k")
            out+=f"  have h{j} : run0 p ({t}*k) {s.conf(u)} = some {s.conf(v)} := by\n"
            out+=f"    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using sweep{side} p {u.q} {s.word(lp)} {s.word(rp)} {s.word(I)} {s.word(O)} {t} atom{j} k ({s.tape(tailL)}) ({s.tape(tailR)})\n"
    assert ops
    ex="h0"
    for j in range(1,len(ops)):
        ex=f"join0 ({ex}) h{j}"
    out+=f"  have H := {ex}\n"
    if end.l!=y.l: out+="  rw [alignL k] at H\n"
    if end.r!=y.r: out+="  rw [alignR k] at H\n"
    out+=f"  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show {'+'.join(times)}={base}+{slope}*k by omega] using H\n"
    out+=f"theorem growth (k : Nat) : run0 p ({base}+{slope}*k) (family ({q}*k+{r})) = some (family ({a}*k+{b})) := by\n"
    out+="  simpa only [family,rep_affine,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using raw k\n"
    return out+f"end {name}\n\n"

def emit(machine,index,row,result):
    entry,f,q,branches=result
    ns=f"M{index:03d}"
    out=f"-- {machine}\nnamespace {ns}\ndef p : PartialMachine := fun s =>\n  match s.1.val,s.2 with\n"
    for j,a in enumerate(row):
        v="none" if not a else f"some ⟨{'true' if (a-1)&2 else 'false'},{'true' if (a-1)&1 else 'false'},{(a-1)>>2}⟩"
        out+=f"  | {j//2},{'true' if j%2 else 'false'} => some ({v})\n"
    out+="  | _,_ => none\n"
    out+=f"def family (k : Nat) : Z0 := {s.conf(f)}\n"
    out+=f"theorem first : run0 p {entry} ⟨0,[],[]⟩ = some (family 0) := by decide\n"
    rs=sorted(branches)
    out+=f"def good (n : Nat) : Prop := n % {q} ∈ [{','.join(map(str,rs))}]\n\n"
    for r in rs:
        out+=emit_branch(r,q,branches[r])
    out+="theorem closed (n : Nat) (hn : good n) : ∃ t j, 0 < t ∧ good j ∧ run0 p t (family n) = some (family j) := by\n"
    out+=f"  let k := n / {q}\n"
    out+=f"  have hc : {' ∨ '.join(f'n % {q} = {r}' for r in rs)} := by simpa [good] using hn\n"
    if len(rs)>1:
        out+="  rcases hc with "+" | ".join("hr" for _ in rs)+"\n"
    else:
        out+="  have hr := hc\n"
    for r in rs:
        base,slope,a,b,*_=branches[r]
        pre="  · " if len(rs)>1 else "  "
        pad="    " if len(rs)>1 else "  "
        out+=f"{pre}have he : n = {q}*k+{r} := by dsimp [k]; omega\n"
        out+=f"{pad}refine ⟨{base}+{slope}*k,{a}*k+{b},by omega,?_,?_⟩\n"
        out+=f"{pad}· unfold good\n{pad}  simp only [List.mem_cons,List.not_mem_nil,or_false]\n{pad}  omega\n"
        out+=f"{pad}· rw [he]\n{pad}  exact B{r}.growth k\n"
    out+=f"theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=\n  never_of_invariant_family p family good {entry} first (by decide) closed m hm\n#print axioms never\nend {ns}\n\n"
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--shard",type=int,default=0)
    parser.add_argument("--shards",type=int,default=8)
    parser.add_argument("--trace",type=int,default=6000)
    parser.add_argument("--seconds",type=int,default=15)
    parser.add_argument("--blocks",type=int,default=2)
    parser.add_argument("--qmax",type=int,default=12)
    parser.add_argument("--family-cap",type=int,default=100)
    parser.add_argument("--nodes",type=int,default=10000)
    parser.add_argument("--return-cap",type=int,default=6000)
    parser.add_argument("--out",type=Path,default=HERE)
    args=parser.parse_args()
    assert 0<=args.shard<args.shards and args.seconds>0
    root=HERE.parents[1]
    roster=(root/"resources/11-29-2026-BB6_holdouts_515.txt").read_text().splitlines()
    pending=(root/"resources/11-29-26-new-holdout-reductions.txt").read_text().splitlines()
    excluded={line.split()[0] for line in pending if re.fullmatch(r"[01-].{40}",line.split()[0] if line.split() else "")}
    machines=[m.strip() for m in roster if m.strip()]
    assert len(machines)==515 and len(excluded)==9 and excluded<=set(machines)
    args.out.mkdir(parents=True,exist_ok=True)
    name=f"HoldoutAffineShard{args.shard}"
    ns=f"BB6.Agent26AffineSweep.{name}"
    header=s.HEADER.replace("import SweepPumping","import AffineSweepClosure").replace("BB6.Agent49.Box27LinearSweeps",ns).replace("open BB6Coverage BB6Coverage.Agent31Pump","open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent26AffineSweep")
    records=[]; proofs=[]
    def alarm(*_): raise TimeoutError()
    signal.signal(signal.SIGALRM,alarm)
    for index,machine in enumerate(machines):
        if machine in excluded or index%args.shards!=args.shard:
            continue
        row=row_of(machine); start=time.monotonic()
        signal.alarm(args.seconds)
        try:
            result,count,status=solve(row,args.trace,args.blocks,args.family_cap,args.qmax,args.return_cap,args.nodes)
            record={"index":index,"machine":machine,"status":status,"families":count}
            if result:
                entry,f,q,branches=result
                proof=emit(machine,index,row,result)
                proofs.append(proof)
                record.update({"entry":entry,"modulus":q,"branches":[{"r":r,"base":v[0],"slope":v[1],"multiplier":v[2],"constant":v[3]} for r,v in sorted(branches.items())]})
        except TimeoutError:
            record={"index":index,"machine":machine,"status":"budget exhausted"}
        finally:
            signal.alarm(0)
        record["seconds"]=round(time.monotonic()-start,3)
        records.append(record)
        print(json.dumps(record),flush=True)
        (args.out/(name+".json")).write_text(json.dumps(records,indent=2)+"\n")
        (args.out/(name+".lean")).write_text(header+"".join(proofs)+f"end {ns}\n")
    print(f"SHARD {args.shard}: {len(proofs)} exact symbolic candidates from {len(records)} representatives",flush=True)

if __name__=="__main__":
    main()

"""Generate exact aligned-block pair invariants for the original BlockPair checker.
Usage: python3 block_pair_cert.py TABLE WIDTH LEFT_DEPTH RIGHT_DEPTH LABEL [CAP]
All certificates start in a blank block at its leftmost cell. No trace limit.
Depth may be an integer window size or mode:k:threshold:period, where mode 0
extends equal-symbol runs and mode 1 extends bitwise-complement runs.
Adaptive syntax v:default;symbol=depth;previous,symbol=depth and
r:mode:k:t:m;symbol=mode:k:t:m. Only discovery changes; the same
original-machine Lean checker verifies every generated edge and joint row.
"""
import sys, os
from collections import defaultdict,deque
from functools import lru_cache
from pathlib import Path

def discover(table,w,ld,rd,cap):
    p=[table[i:i+3] for i in range(0,36,3)]
    @lru_cache(None)
    def exit(q,d,a):
        h=0 if d else w-1;b=a;seen=set()
        while 0<=h<w:
            key=(q,h,b)
            if key in seen:raise ValueError('internal loop')
            seen.add(key);mv=p[2*q+((b>>h)&1)]
            if mv=='---':raise ValueError('unassigned transition')
            b=(b&~(1<<h))|(int(mv[0])<<h);q=ord(mv[2])-65;h+=1 if mv[1]=='R' else -1
        return q,h==w,b
    states=[[()],[()]];ids=[{():0},{():0}];depth=[ld,rd]
    def push(side,old,b):
        par=depth[side];prev=states[side][old]
        if isinstance(par,dict) and 'run' in par:
            mode,k,t,m=par.get(b,par['run'])
            if not prev and b==0:z=()
            elif prev and ((prev[-1][0]==b) if mode==0 else (prev[-1][0]^b)==(2**w-1)):
                n=prev[-1][1];z=prev[:-1]+((b,n+1 if n<t+m-1 else t),)
            else:z=(prev+((b,1),))[-k:]
        elif isinstance(par,(int,dict)):
            k=par if isinstance(par,int) else par.get((prev[-1],b),par.get(b,par[None])) if prev else par.get(b,par[None])
            z=(prev+(b,))[-k:]
            while z and z[0]==0:z=z[1:]
        else:
            mode,k,t,m=par
            if not prev and b==0:z=()
            elif prev and ((prev[-1][0]==b) if mode==0 else (prev[-1][0]^b)==(2**w-1)):
                n=prev[-1][1];z=prev[:-1]+((b,n+1 if n<t+m-1 else t),)
            else:z=(prev+((b,1),))[-k:]
        if z not in ids[side]:ids[side][z]=len(states[side]);states[side].append(z)
        return ids[side][z]
    edges=[defaultdict(set),defaultdict(set)];waiting=[defaultdict(list),defaultdict(list)]
    for e in edges:e[0].add((0,0))
    seen=set();todo=deque();rows=defaultdict(list)
    def add(q,d,a,l,r):
        z=(q,d,a,l,r)
        if z not in seen:
            if len(seen)>=cap:raise ValueError('cap exceeded')
            exit(q,d,a);seen.add(z);todo.append(z)
    def pop(z,e):
        q,d,a,l,r=z;n,dr,b=exit(q,d,a);old,x=e
        if dr:add(n,True,x,push(0,l,b),old)
        else:add(n,False,x,old,push(1,r,b))
    add(0,True,0,0,0)
    while todo:
        z=todo.popleft();q,d,a,l,r=z;n,dr,b=exit(q,d,a)
        side=int(dr);old=l if dr else r;dst=push(1-side,old,b)
        rows[l].append((q,d,a,r,dst))
        e=(old,b)
        if e not in edges[1-side][dst]:
            edges[1-side][dst].add(e)
            for t in waiting[1-side][dst]:pop(t,e)
        x=r if dr else l;waiting[side][x].append(z)
        for e in sorted(edges[side][x]):pop(z,e)
    return states,edges,rows,len(seen)

def emit(table,w,ld,rd,label,cap=20000):
    states,edges,rows,n=discover(table,w,ld,rd,cap)
    print(label,'joint states',n,'DFA states',[len(s) for s in states],'edges',[sum(map(len,e.values())) for e in edges])
    ns='BB6.Agent32Raw30'+label
    fast=os.environ.get('FAST_BLOCK_PAIR')=='1'
    def b(x):return str(bool(x)).lower()
    def sym(x):return f'(Sym.ofCode {x})'
    def vec(xs):return '#[\n'+',\n'.join(xs)+'\n]'
    def lis(xs):return '['+','.join(xs)+']'
    lines=[f'import {"Fast" if fast else ""}BlockPair{w}','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}',f'open BB6BlockFAR{w} BB6.Agent32{"Fast" if fast else ""}BlockPair{w}',f'-- {table}','def M : Table := fun q b => match q.val,b with']
    for i in range(12):
        mv=table[3*i:3*i+3]
        if mv!='---':lines.append(f'  | {i//2},{b(i%2)} => some ⟨{b(int(mv[0]))},{b(mv[1]=="R")},{ord(mv[2])-65}⟩')
    lines+=['  | _,_ => none','def table : BB6Coverage.PartialMachine := partialTable M']
    data=[vec(lis(f'({old},{sym(x)})' for old,x in sorted(edges[side][i])) for i in range(len(states[side]))) for side in range(2)]
    def row(q,d,a,r,dst):
        return f'⟨⟨{q},{b(d)},{sym(a)},{r}⟩,{dst}⟩'
    def sparse(items):
        items=list(items)
        if not items:return '.empty'
        if len(items)==1 and items[0][0]==0:return f'(.leaf {items[0][1]})'
        return '(.branch '+sparse((i//2,v) for i,v in items if not i%2)+' '+sparse((i//2,v) for i,v in items if i%2)+')'
    if fast:
        def rowmap(i):
            items=[(((2*q+int(d))*(2**w)+a)+(12*2**w)*r,row(q,d,a,r,dst)) for q,d,a,r,dst in sorted(rows[i])]
            assert len(items)==len(set(k for k,_ in items))
            return sparse(items)
        data+=[vec(rowmap(i) for i in range(len(states[0])))]
    else:
        data+=[vec(lis(row(q,d,a,r,dst) for q,d,a,r,dst in sorted(rows[i])) for i in range(len(states[0])))]
    lines.append('def C : Cert := ⟨'+','.join(data)+'⟩')
    # Split kernel reduction into independently checked row ranges.  This avoids
    # a single giant decide proof retaining every reduction in memory.
    row_proofs=[]
    if n <= 300:
        row_proofs=['theorem rows_ok : C.rowsCheck M = true := by decide']
    else:
        size=8 if fast else 16
        chunks=[(i,min(size,len(states[0])-i)) for i in range(0,len(states[0]),size)]
        for j,(i,k) in enumerate(chunks):
            row_proofs.append(f'theorem rows_chunk{j} : (List.range\' {i} {k}).all (C.rowsAt M) = true := by decide')
        ranges=' ++ '.join(f"List.range' {i} {k}" for i,k in chunks)
        hs=', '.join(f'rows_chunk{j}' for j in range(len(chunks)))
        row_proofs.extend(['theorem rows_ok : C.rowsCheck M = true := by',
            f'  change (List.range {len(states[0])}).all (C.rowsAt M) = true',
            f"  rw [show List.range {len(states[0])} = {ranges} by decide]",
            f'  simp only [List.all_append, {hs}, Bool.true_and]'])
    lines += ['theorem zeroL : (0,Sym.zero) ∈ atEdge C.left 0 := by decide','theorem zeroR : (0,Sym.zero) ∈ atEdge C.right 0 := by decide',*row_proofs,'theorem entry_ok : C.Invariant blockBlank := by','  exact ⟨0,0,rfl,rfl,by decide⟩','theorem entry : run M 0 primBlank = some blockBlank.render := by','  rw [render_blank]; rfl','theorem never (m : BB6Coverage.Machine) (hm : BB6Coverage.compatible table m) :','    BB6Coverage.NeverHalts m :=','  transfer_never M m hm (C.forever_from_entry M zeroL zeroR rows_ok blockBlank entry_ok 0 entry)','#print axioms never',f'end {ns}']
    Path('Raw30'+label+'.lean').write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    def parse(x):
        if x.startswith('v:'):
            base,*rules=x[2:].split(';')
            out={None:int(base)}
            for rule in rules:
                key,value=rule.split('=')
                key=tuple(map(int,key.split(','))) if ',' in key else int(key)
                out[key]=int(value)
            assert all(v>0 for v in out.values())
            return out
        if x.startswith('r:'):
            base,*rules=x[2:].split(';')
            def runparam(s):
                mode,k,t,m=map(int,s.split(':'))
                assert mode in (0,1) and min(k,t,m)>0
                return mode,k,t,m
            out={'run':runparam(base)}
            for rule in rules:
                key,value=rule.split('=')
                out[int(key)]=runparam(value)
            return out
        if ':' not in x:return int(x)
        mode,k,t,m=map(int,x.split(':'))
        assert mode in (0,1) and min(k,t,m)>0
        return mode,k,t,m
    emit(sys.argv[1],int(sys.argv[2]),parse(sys.argv[3]),parse(sys.argv[4]),sys.argv[5],int(sys.argv[6]) if len(sys.argv)>6 else 20000)

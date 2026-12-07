"""Untrusted discovery/emission for exact E/F-quotiented six-hole certificates."""
from pathlib import Path
from collections import Counter,defaultdict,deque
import sys,json,os
from generate_slice import simulate,cert,boolean
ROOT=[8,-1,11,-1,13,13,-1,-1,-1,-1,-1,-1]

def gram(k):return 0,lambda x,b: ((x<<1)|b)&((1<<k)-1)
def rle(n,cap,mod):
    def push(x,b):
        bit,runs=x
        if bit!=b:return (b,(1,)+runs[:n-1])
        j=runs[0]
        if j==0:return x
        return (b,(j+1 if j<cap+mod-1 else cap,)+runs[1:])
    return (0,(0,)),push

def learn(row,desc,limit=5000,other=None):
    initial,P=desc;initialR,PR=other or desc
    tab=[[initial],[initialR]];ids=[{initial:0},{initialR:0}];D=[{},{}];push=[P,PR]
    def dfa(d,i,b):
        k=(i,b)
        if k in D[d]:return D[d][k]
        y=push[d](tab[d][i],b);j=ids[d].get(y)
        if j is None:j=len(tab[d]);tab[d].append(y);ids[d][y]=j
        D[d][k]=j;return j
    edges=[defaultdict(set),defaultdict(set)];wait=[defaultdict(list),defaultdict(list)]
    for e in edges:e[0].add((0,0))
    seen={(0,0,0,0)};todo=[(0,0,0,0)];failure=False;capped=False
    def add(x):
        nonlocal failure,capped
        if x not in seen:
            seen.add(x);todo.append(x)
            if row[2*x[0]+x[1]]<=0:failure=True
            if len(todo)>=limit:capped=True
    def pop(x,edge,pushed):
        q,b,l,r=x;m=row[2*q+b]-1;s=m>>2;c,pre=edge
        if m&1:add((s,c,pushed,pre))
        else:add((s,c,pre,pushed))
    def addEdge(d,x,b,pre):
        if (b,pre) in edges[d][x]:return
        e=(b,pre);edges[d][x].add(e)
        for c,j in wait[d][x]:
            pop(c,e,j)
            if failure or capped:return
    i=0
    while i<len(todo) and not failure and not capped:
        c=todo[i];i+=1;q,b,l,r=c;m=row[2*q+b]-1;w=(m>>1)&1;d=not(m&1)
        if m<0:failure=True;break
        x=(r if d else l);j=dfa(d,x,w);addEdge(d,j,w,x)
        z=l if d else r;wait[1-d][z].append((c,j))
        for e in edges[1-d][z]:
            pop(c,e,j)
            if failure or capped:break
    if failure or capped:return None
    return dict(edges=[[sorted(edges[d][k]) for k in range(len(tab[d]))] for d in (0,1)],pushes=[[[D[d].get((k,b),0) for b in (0,1)] for k in range(len(tab[d]))] for d in (0,1)],seen=sorted(seen))

def specs():
    return [('g'+str(k),gram(k)) for k in [1,2,3,4,5,6,7]]+[(f'r{n},{cap},{mod}',rle(n,cap,mod)) for n in [1,2,3] for cap in [1,2,3,4] for mod in [1,2,3]]

def solve(row):
    for name,desc in specs():
        c=learn(row,desc)
        if c:return name,c
    return None,None

def simulate_long(row,N=20000,window=256):
    q=h=l=r=0;hist=[];seen={};byq=[deque(maxlen=window) for _ in range(6)]
    for t in range(N+1):
        i=2*q+(l&1);a=row[i]
        if a<0:return ('last' if row.count(-1)==1 and 0 not in row else 'hole',i,t)
        if not a:return ('halt',t)
        key=(q,l,r);j=seen.get(key)
        if j is not None:
            right=h>=hist[j][1];bound=(min if right else max)([h]+[x[1] for x in hist[j:t]]);return ('cycle',j,t-j,right,bound)
        seen[key]=t
        if t and t%4==0:
            lo=hi=h;prev=t
            for j in reversed(byq[q]):
                if t-j>4*window:break
                for k in range(prev-1,j-1,-1):lo=min(lo,hist[k][1]);hi=max(hi,hist[k][1])
                prev=j;q0,h0,l0,r0=hist[j]
                if h>=h0 and r==r0 and ((l^l0)&((1<<(h0-lo+1))-1))==0:return ('cycle',j,t-j,True,lo)
                if h<=h0 and l==l0 and ((r^r0)&((1<<(hi-h0))-1))==0:return ('cycle',j,t-j,False,hi)
        hist.append((q,h,l,r));byq[q].append(t)
        n=a-1;w=(n>>1)&1;q=n>>2
        if n&1:l=((l>>1)<<2)|(w<<1)|(r&1);r>>=1;h+=1
        else:l>>=1;r=(r<<1)|w;h-=1
    return ('timeout',)

def rescue(row):
    w=simulate_long(row,2000,64)
    if w[0]!='timeout':return w,None
    from refined_far import hinted,d16_modular,d2_aligned
    h,c=hinted(row,learn,rle)
    if c is not None:return h,c
    h,c=d2_aligned(row,learn)
    if c is not None:return h,c
    h,c=d16_modular(row,learn)
    if c is not None:return h,c
    base=specs();extra=[(f'g{k}',gram(k)) for k in [8,9,10]]+[(f'r{n},{c},{m}',rle(n,c,m)) for n in [1,2,3,4] for c in [1,2,3,4,5,6] for m in [1,2,3,4] if n>3 or c>4 or m>3]
    for name,d in extra:
        c=learn(row,d,20000)
        if c:return ('far',name),c
    pool=base[:7]+[(n,d) for n,d in base[7:] if n.startswith('r1,') or n.startswith('r2,1,') or n.startswith('r2,2,')]
    for n1,d1 in pool:
        for n2,d2 in pool:
            if n1==n2:continue
            c=learn(row,d1,10000,d2)
            if c:return ('far',n1+';'+n2),c
    return ('timeout',),None

def rename(v):return v+4 if 17<=v<=20 else v-4 if 21<=v<=24 else v
def sym(row,s):return s<8 and all(row[i]==rename(row[i^2 if i>=8 else i]) for i in range(12))
HARD=(8,17,11,2,13,13,14,18,23,-1,3,21)
COUNTER_ROWS=(
    (8,-1,11,15,13,13,2,20,9,24,11,4),
    (8,16,11,-1,13,13,12,20,23,4,18,21),
    (8,20,11,13,13,13,3,23,4,-1,2,13),
)
SWEEP_ROWS=(
    (8,17,11,22,13,13,12,20,3,2,20,-1),
    (8,21,11,4,13,13,12,20,17,3,-1,11),
    (8,17,11,4,13,13,12,20,21,11,-1,3),
    (8,19,11,16,13,13,12,20,4,23,-1,17),
)
def ef_conjugate(row):
    return tuple(rename(row[i ^ 2 if i >= 8 else i]) for i in range(12))
KNOWN_ROWS=tuple(x for row in (*COUNTER_ROWS,HARD,*SWEEP_ROWS) for x in (row,ef_conjugate(row)))
KNOWN_INDEX={row:i for i,row in enumerate(KNOWN_ROWS)}

COUNTER14_ROWS=(
    (8,9,11,20,13,13,14,3,8,22,19,-1),
    (8,9,11,20,13,13,14,3,8,22,3,-1),
    (8,9,11,20,13,13,14,3,8,24,20,-1),
    (8,9,11,20,13,13,14,3,8,22,15,-1),
    (8,9,11,17,13,13,14,3,8,24,20,-1),
    (8,9,11,20,13,13,14,3,8,24,16,-1),
    (8,23,11,18,13,13,14,3,21,18,15,-1),
)

COUNTER20_ROWS=(
    (8,1,11,-1,13,13,14,20,3,24,6,16),
    (8,16,11,-1,13,13,14,20,23,4,6,21),
    (8,1,11,-1,13,13,14,20,3,24,8,16),
    (8,16,11,-1,13,13,14,20,23,4,8,21),
    (8,1,11,24,13,13,14,20,3,4,20,-1),
    (8,1,11,20,13,13,14,20,3,24,4,-1),
)

COUNTER16V17_ROWS=(
    (8,23,11,6,13,13,16,17,8,3,19,-1),
    (8,23,11,6,13,13,16,17,18,3,19,-1),
    (8,-1,11,22,13,13,16,17,9,24,19,4),
    (8,-1,11,24,13,13,16,17,22,17,19,4),
)
def initial_known_rows(d,v):
    known=KNOWN_ROWS
    if (d,v)==(2,20):known=(*known,(8,0,11,20,13,13,2,13,22,4,23,5))
    if (d,v)==(2,18):known=(*known,(8,3,11,18,13,13,2,23,4,18,1,0))
    if (d,v)==(2,6):known=(*known,(8,3,11,6,13,13,2,23,3,12,19,0),(8,3,11,6,13,13,2,23,4,12,19,0),(8,23,11,6,13,13,2,19,3,5,17,0),(8,21,11,6,13,13,2,20,3,8,19,0),(8,21,11,6,13,13,2,19,3,7,17,0),(8,24,11,6,13,13,2,17,15,2,4,0),(8,24,11,6,13,13,2,17,15,10,4,0),(8,3,11,6,13,13,2,19,23,0,3,12),(8,3,11,6,13,13,2,19,23,0,4,12))
    if (d,v)==(3,6):known=(*known,(8,15,11,6,13,13,3,20,22,14,-1,13),(8,15,11,6,13,13,3,20,22,18,-1,13))
    if (d,v)==(12,17):
        from generate_sweep_bank import ROWS
        known=(*known,*(x for row in ROWS for x in (row,ef_conjugate(row))))
    if (d,v)==(14,3):known=(*known,*COUNTER14_ROWS)
    if (d,v)==(14,20):known=(*known,*COUNTER20_ROWS)
    if (d,v)==(16,1):known=(*known,(8,19,11,6,13,13,16,1,8,23,3,-1))
    if (d,v)==(16,17):known=(*known,*COUNTER16V17_ROWS)
    if (d,v)==(16,20):known=(*known,(8,16,11,-1,13,13,16,20,23,4,18,21))
    return known

# Exact known long halts; simulate_long must independently replay the first halt.
LATE_HALTS={
    (8,4,11,20,13,13,2,11,24,0,15,23):4773,
    (8,21,11,6,13,13,2,19,3,8,12,0):6537,
    (8,21,11,6,13,13,2,19,3,8,19,0):5591,
    (8,23,11,6,13,13,2,19,3,8,12,0):6537,
    (8,21,11,6,13,13,2,20,3,14,19,0):5758,
}

LATE_QUERIES={
    (8,20,11,2,13,13,3,17,8,21,-1,15):(10,2035394),
    (8,2,11,4,13,13,3,19,-1,23,13,21):(8,27148),
    (8,4,11,19,13,13,3,23,4,19,-1,11):(10,31159),
    (8,3,11,19,13,13,3,23,4,20,-1,11):(10,31150),
    (8,3,11,20,13,13,3,23,4,20,-1,11):(10,30752),
    (8,13,11,20,13,13,3,23,22,-1,2,24):(9,23837),
    (8,21,11,20,13,13,4,15,17,4,-1,3):(10,24655),
    (8,22,11,19,13,13,16,4,24,9,-1,6):(10,12927),
    (8,23,11,20,13,13,16,8,-1,4,10,21):(8,4281),
    (8,23,11,20,13,13,16,8,-1,4,16,21):(8,4165),
}

def replay_late_query(row,N):
    # No quadratic history storage for very late first queries. The tape
    # interval [-N-1,N+1] contains all visited positions through N steps.
    assert row.count(-1)==1 and 0 not in row
    tape=bytearray(2*N+3);q=0;h=N+1
    for t in range(N+1):
        i=2*q+tape[h];a=row[i]
        if a<0:return ('last',i,t)
        assert a>0
        n=a-1;tape[h]=(n>>1)&1;q=n>>2;h+=1 if n&1 else -1
    return ('timeout',)

def replay_fast_hint(row,hint):
    # A C++ result is only a search hint, never a proof. Reconstruct the
    # actual Python certificate or the actual exact simulated witness.
    if hint is None:return None
    if hint[0]=='far':
        from refined_far import descriptor
        kind,*args=hint[1].split(',')
        c=learn(row,descriptor(kind,tuple(map(int,args)),rle),120000)
        return ['far',c] if c is not None else None
    if hint[0]=='sim':
        w=simulate_long(row,hint[1],hint[2])
        return w if w[0]!='timeout' else None
    return None

def discover(d,s,v,dynamic_out=None):
    root=ROOT.copy();root[6]=d;root[s]=v
    hints=json.loads(Path(os.environ['BOX27_FAST_HINTS']).read_text()) if os.environ.get('BOX27_FAST_HINTS') else {}
    known=initial_known_rows(d,v)
    known_index_by_row={row:i for i,row in enumerate(known)}
    stats=Counter();maxhalt=0
    dynamic_proofs=[]
    unresolved=[]
    def visit(row,weight):
        nonlocal maxhalt
        stats['nodes']+=1;mass=weight*25**row.count(-1)
        w=simulate(row,120)
        if w[0]=='timeout':
            key=tuple(row)
            known_index=known_index_by_row.get(key)
            if known_index is not None: w=['known',known_index]
            elif key in LATE_HALTS:
                t=LATE_HALTS[key]
                w=simulate_long(row,t,64)
                assert w==('halt',t),w
            elif key in LATE_QUERIES:
                i,t=LATE_QUERIES[key]
                w=replay_late_query(row,t)
                assert w==('last',i,t),w
            elif (fast:=replay_fast_hint(row,hints.get(','.join(map(str,row))))) is not None:
                w=fast
            else:
                _,c=solve(key)
                if c is not None:w=['far',c]
                else:
                    u,c=rescue(key)
                    if u[0]=='far':w=['far',c]
                    elif u[0]!='timeout':
                        w=simulate(row,2000)
                        if w[0]=='hole' and row.count(-1)==1 and 0 not in row:w=['last',w[1],w[2]]
                        if w[0]=='timeout':raise RuntimeError(('rescue mismatch',key,u))
                    elif dynamic_out is not None:
                        import sweep_synth as synth
                        res,_,_=synth.solve(key,1)
                        if res is None:res,_,_=synth.solve(key,2)
                        if res is None and -1 in key:
                            # A branch is a coverage split on any unfilled slot,
                            # not a claim that the blank run queries that slot.
                            # Full children are checked independently by audit_sound.
                            w=['split',key.index(-1),0]
                        elif res is None:
                            from refined_far import expanded_literal
                            h,c=expanded_literal(key,learn,rle)
                            if c is not None:w=['far',c]
                            else:
                                unresolved.append(key)
                                print('unresolved full literal',key,flush=True)
                                w=['unresolved']
                        else:
                            idx=len(known)+len(dynamic_proofs)
                            dynamic_proofs.append((key,res))
                            known_index_by_row[key]=idx
                            w=['known',idx]
                            print('synthesized',idx,key,'entry/cost',res[0],res[2:4],flush=True)
                    else:raise RuntimeError(('unresolved',key))
        tag=w[0]
        if tag in ('hole','split'):
            i,t=w[1:]
            if tag=='hole' and row.count(-1)==1 and 0 not in row:
                maxhalt=max(maxhalt,t);stats['last']+=1;stats['last_mass']+=mass;return ['last',i,t]
            orbit=sym(row,i);stats['orbit' if orbit else 'branch']+=1
            return ['orbit' if orbit else 'branch',i,[visit(row[:i]+[j]+row[i+1:],weight*(2 if orbit and j>=17 else 1)) for j in range(21 if orbit else 25)]]
        if tag in ('halt','last'):maxhalt=max(maxhalt,w[-1])
        stats[tag]+=1;stats[tag+'_mass']+=mass;return list(w)
    t=visit(root,1)
    assert sum(stats[k] for k in ('halt_mass','cycle_mass','last_mass','far_mass','known_mass','unresolved_mass'))==25**6
    if unresolved:
        (Path(dynamic_out)/'unresolved.json').write_text(json.dumps(unresolved,indent=2)+'\n')
        raise RuntimeError(("unresolved complete literals",len(unresolved),unresolved))
    if dynamic_out is not None:
        from dynamic_sweep_bank import write_bank
        prefix=f'Box27Orbit{d:02d}V{v:02d}'
        write_bank(prefix,dynamic_proofs,dynamic_out)
        # Persist the exact discovery index order, including fixed and synthesized rows.
        (Path(dynamic_out)/(prefix+'KnownRows.json')).write_text(
            json.dumps([*known,*(row for row,_ in dynamic_proofs)],separators=(',',':'))+'\n')
    print(d,s,v,dict(stats),'max live halt',maxhalt,flush=True);return t,max(255,maxhalt+6)

def emit(d,s,v,tree,B,out,limit=251,partlimit=600,dynamic=False):
    prefix=f'Box27Orbit{d:02d}V{v:02d}';ns=f'BB6.Agent49.{prefix}';out=Path(out);out.mkdir(parents=True,exist_ok=True)
    head=f'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent13BlankDelay\nopen BB6.Agent49.Box27Slice (Good split_good)\nopen BB6.Agent49.Box27OrbitTree (Tree audit audit_sound split_ef_good representative)\nopen BB6.Agent13.Box17 (decode slot)\n'
    def size(t):return 1+sum(size(c) for c in t[2]) if t[0] in ('branch','orbit') else 1
    # Ordinary decide can reduce literal rows, but not an opaque proof-bearing
    # Array.map/append. The kernel checks the ordered bank equality once in Core.
    def uses_known(t):
        return t[0]=='known' or (t[0] in ('branch','orbit') and any(uses_known(c) for c in t[2]))
    def term(t):
        tag,*a=t
        if tag=='halt':return f'.terminal (.halt {a[0]})'
        if tag=='last':return f'.terminal (.last {a[0]} {a[1]})'
        if tag=='cycle':return f'.terminal (.cycle {a[0]} {a[1]} {boolean(a[2])} ({a[3]}))'
        if tag=='known':return f'.terminal (.cert {a[0]})'
        if tag=='far':return '.automata '+cert(a[0])
        i,k=a;return f'.{tag} {i} ['+',\n'.join(f'({j}, {term(u)})' for j,u in enumerate(k))+']'
    core=prefix+'Core';imports='import Box27OrbitTree\nimport Box27EarlyTerminal\nimport Box27ReturnBank\n'
    if (d,v)==(12,17):imports=imports.replace('Box27ReturnBank','Box27D12V17Bank')
    known=f'''def known : Array PartialMachine := BB6.Agent49.Box27ReturnBank.known {B}
theorem knownGood (i : Nat) (q : PartialMachine)
    (h : known[i]? = some q) : Good {B} q :=
  BB6.Agent49.Box27ReturnBank.knownGood {B} i q h
'''
    if (d,v)==(12,17):known=known.replace('Box27ReturnBank','Box27D12V17Bank')
    elif dynamic:
        imports=imports.replace('Box27ReturnBank',prefix+'Bank')
        known=known.replace('Box27ReturnBank',prefix+'Bank')
    if uses_known(tree):
        bank_module='Box27D12V17Bank' if (d,v)==(12,17) else prefix+'Bank' if dynamic else 'Box27ReturnBank'
        bank_ns='BB6.Agent49.'+bank_module
        rows=json.loads((out/(prefix+'KnownRows.json')).read_text()) if dynamic else initial_known_rows(d,v)
        assert all(len(row)==12 and all(-1<=x<=24 for x in row) for row in rows)
        literal='#[\n  '+',\n  '.join(
            'BB6.Agent49.Box27LiteralBank.literalRow ['+
            ', '.join('none' if x<0 else f'some {x}' for x in row)+']' for row in rows)+'\n]'
        imports+='import Box27LiteralBank\n'
        known=f'''def proofBank : Array PartialMachine := {bank_ns}.known {B}
def known : Array PartialMachine := {literal}
theorem bankChecked : BB6.Agent49.Box27LiteralBank.check proofBank known = true := by decide +kernel
theorem knownGood (i : Nat) (q : PartialMachine) (h : known[i]? = some q) : Good {B} q :=
  BB6.Agent49.Box27LiteralBank.checked_good {B} proofBank known ({bank_ns}.knownGood {B}) bankChecked i q h
#print axioms knownGood
'''
    (out/(core+'.lean')).write_text(imports+head+f'def base : PartialMachine := refine (BB6.Agent49.Box27EarlyTerminal.base {d}) (slot {s}) (decode {v})\n'+known+f'end {ns}\n')
    parts=[];buf=[];count=0;serial=0;joins=[]
    def flush():
        nonlocal buf,count
        if not buf:return
        name=f'{prefix}Part{len(parts):04d}';parts.append(name)
        (out/(name+'.lean')).write_text('import '+core+'\n'+head+'\n'.join(buf)+f'\nend {ns}\n');buf=[];count=0
    def go(t,p):
        nonlocal serial,count
        i=serial;serial+=1;n=f'g{i}';z=size(t)
        if z<=limit:
            if count+z>partlimit:flush()
            buf.append(f'def p{i} : PartialMachine := {p}\ndef t{i} : Tree := {term(t)}\ntheorem c{i} : audit {B} known 6 p{i} t{i} = true := by decide\ntheorem {n} : Good {B} p{i} := audit_sound {B} known knownGood 6 p{i} t{i} c{i}\n');count+=z;return n
        tag,sl,k=t;names=[go(c,f'(refine {p} (slot {sl}) (decode {j}))') for j,c in enumerate(k)];orbit=tag=='orbit'
        intro=f'  apply split_ef_good {B} {p} {sl} (by decide)\n  intro v hr\n  have hle : v.val ≤ 20 := of_decide_eq_true hr\n' if orbit else f'  apply split_good {B} {p} {sl}\n  intro v\n'
        joins.append(f'theorem {n} : Good {B} {p} := by\n'+intro+'  have hv : '+' ∨ '.join(f'v = {j}' for j in range(len(k)))+' := by omega\n  rcases hv with '+'|'.join(['rfl']*len(k))+'\n'+''.join('  · exact '+x+'\n' for x in names));return n
    name=go(tree,'base');flush()
    source=''.join('import '+p+'\n' for p in parts)+'import Box27CanonicalFrontier\n'+head+'\n'.join(joins)+f'\ntheorem bound : Good {B} base := {name}\n'
    source+=f'''theorem source_bound (m : Machine) (hm : BB6.Agent49.Box27CanonicalFrontier.child {d} {v} m) : WeightedBound {B} m := by
  rcases hm with ⟨hf,hd,hv⟩
  apply bound m
  unfold base
  change m (slot {s}) = decode {v} at hv
  rw [← hv]
  exact compatible_refine _ m _ (BB6.Agent49.Box27EarlyTerminal.base_compatible {d} m hf hd)
#print axioms bound
#print axioms source_bound
end {ns}
'''
    (out/(prefix+'Source.lean')).write_text(source);print(prefix,len(parts),serial,len(joins),flush=True)
if __name__=='__main__':
    d,s,v=map(int,sys.argv[1:4]);out=sys.argv[4]
    dynamic='--synthesize' in sys.argv[5:]
    if dynamic and (d,v)==(12,17):raise ValueError('use the explicit 12/17 bank')
    t,B=discover(d,s,v,out if dynamic else None);emit(d,s,v,t,B,out,dynamic=dynamic)

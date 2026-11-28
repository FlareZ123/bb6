import json,sys
from collections import defaultdict
from pathlib import Path
from rle import check,table

def minimize(D,edges,states,tab):
    old = [[0]*len(x) for x in tab]
    while True:
        ctx = [[set() for _ in x] for x in old]
        for q,a,l,r in states:
            ctx[0][l].add((q,a,old[1][r]));ctx[1][r].add((q,a,old[0][l]))
        new=[]
        for side in range(2):
            ids={};groups=[]
            for i,c in enumerate(ctx[side]):
                key=(old[side][i],frozenset(c),tuple(old[side][D[side][i,b]] if (i,b) in D[side] else -1 for b in (0,1)))
                groups.append(ids.setdefault(key,len(ids)))
            new.append(groups)
        if new==old:break
        old=new
    ds,ps=[],[]
    for side in range(2):
        size=max(old[side])+1;d,p=[0]*(2*size),[set() for _ in range(size)]
        for (i,b),j in D[side].items():
            a,c=old[side][i],old[side][j];d[2*a+b]=c;p[c].add((b,a))
        p[0].add((0,0));ds.append(d);ps.append(p)
    ns={(q,a,old[0][l],old[1][r]) for q,a,l,r in states}
    return ds,ps,ns

def verify(p,ds,ps,states):
    assert (0,0,0,0) in states
    assert all((0,0) in x[0] for x in ps)
    for q,a,l,r in states:
        w,d,n=p[2*q+a]
        if d:
            dest=ds[0][2*l+w];assert (w,l) in ps[0][dest]
            assert all((n,b,dest,j) in states for b,j in ps[1][r])
        else:
            dest=ds[1][2*r+w];assert (w,r) in ps[1][dest]
            assert all((n,b,j,dest) in states for b,j in ps[0][l])

def trie(s):
    if not s:return '.empty'
    if s=={0}:return '.leaf'
    return '(.branch '+trie({x//2 for x in s if x%2==0})+' '+trie({x//2 for x in s if x%2==1})+')'

def graph(d,p):
    return '⟨#['+','.join(map(str,d))+'],#['+','.join('['+','.join('('+str(bool(b)).lower()+','+str(j)+')' for b,j in sorted(v))+']' for v in p)+']⟩'

def emit(id,s,ds,ps,states):
    p=table(s); ns=f'BB6.Agent8Raw54.StackBank.Case{id}'
    lines=['import Raw54StackInvariant','import Raw54SymbolicBank','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8Raw54.StackInvariant',f'def codes : List Nat := [{",".join(str(24 if v is None else 12*v[0]+6*v[1]+v[2]) for v in p)}]', 'abbrev p := BB6Coverage.SymbolicSweep.Bank.decode codes','def leftGraph : Graph := '+graph(ds[0],ps[0]),'def rightGraph : Graph := '+graph(ds[1],ps[1])]
    rows=defaultdict(set)
    for q,a,l,r in states:rows[2*q+a,l].add(r)
    for i in range(12):lines.append(f'def row{i} : Array Trie := #['+','.join(trie(rows[i,l]) for l in range(len(ds[0])//2))+']')
    lines+=['def cert : Cert := ⟨leftGraph,rightGraph,#['+','.join('row'+str(i) for i in range(12))+']⟩']
    for i in range(12):lines.append(f'theorem row_checked{i} : rowCheck p cert {i//2} {str(bool(i%2)).lower()} = true := by decide +kernel')
    lines+=['theorem checked : check p cert = true := by','  apply check_of_rows','  · decide +kernel','  · decide +kernel','  · decide +kernel','  · intro q a','    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega','    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a']
    lines+=['    · exact row_checked'+str(i) for i in range(12)]
    lines+=['theorem cover (B : Nat) : Cover (WeightedBound B) p := BB6.Agent8Raw54.StackInvariant.cover p cert checked B','#print axioms cover','end '+ns]
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    out=Path(sys.argv[1]);out.mkdir(exist_ok=True)
    for rec in map(json.loads,Path('rle.log').read_text().splitlines()):
        if 'table' not in rec:continue
        i,s=rec['id'],rec['table']; p=table(s);ok,n,edges,seen,D,tab=check(p,rec['l'],rec['r'])
        assert ok;ds,ps,states=minimize(D,edges,seen,tab);verify(p,ds,ps,states)
        print(i,n,len(states),[len(d)//2 for d in ds],flush=True)
        (out/f'Raw54Stack{i}.lean').write_text(emit(i,s,ds,ps,states))

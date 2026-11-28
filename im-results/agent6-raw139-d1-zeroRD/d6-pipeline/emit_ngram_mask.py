"""Generate a finite row-mask n-gram certificate from strong_emit JSONL.
Every support list is bound to its independently emitted mask in Lean.
"""
import collections,json,pathlib,sys

def tree(items,default,key='i'):
    if not items:return default
    if len(items)==1:
        k,v=items[0];return f'if {key} = {k} then {v} else {default}'
    mid=len(items)//2
    return f'if {key} < {items[mid][0]} then ({tree(items[:mid],default,key)}) else ({tree(items[mid:],default,key)})'

def emit(c,chunk=16):
    assert c['type']=='ng'
    k=c['k'];M=1<<k;rows=collections.defaultdict(set)
    for x in c['states']:
        rows[x//M].add(x%M)
    masks=sorted((i,hex(sum(1<<r for r in rs))) for i,rs in rows.items())
    words=sorted((i,'['+','.join(map(str,sorted(rs)))+']') for i,rs in rows.items())
    edges=[sum(v<<(2*x) for x,v in e) for e in c['edges']]
    lines=[f'namespace H{c["id"]}',f'def ctr : PartialMachine := FAR.fromCodes {c["p"]}',
           'def masks (i : Nat) : Nat := '+tree(masks,'0'),
           'def words (i : Nat) : List Nat := '+tree(words,'[]'),
           f'def cert : BB6.Agent6NGramMask.Cert := ⟨{k-1},{hex(edges[0])},{hex(edges[1])},masks,words⟩']
    ns='BB6.Agent6NGramMask'
    roots=[]
    for j in range(12):
        q=j//2;a='true' if j%2 else 'false';f=f'ctr cert {q} {a}'
        def rec(lo,n):
            name=f'row{j}_{lo}_{n}'
            sig=f'private theorem {name} : {ns}.rangeCheck {f} {lo} {n} = true := '
            if n<=chunk:lines.append(sig+'by decide +kernel')
            else:
                m=n//2;x=rec(lo,m);y=rec(lo+m,n-m)
                lines.append(sig+f'{ns}.rangeJoin {f} {lo} {m} {n-m} {x} {y}')
            return name
        roots.append((f,rec(0,M)))
    lines+=['theorem checked : BB6.Agent6NGramMask.Valid ctr cert := by',
            '  refine ⟨by decide +kernel, ?_⟩', '  intro q a l hl',
            '  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega',
            '  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases a',
            '  all_goals first']
    for f,h in roots:lines.append(f'    | exact {ns}.rangeSound {f} {h} l hl')
    lines += [f'theorem never (m : Machine) (hm : compatible ctr m) : NeverHalts m := {ns}.never ctr cert checked m hm', '#print axioms never',f'end H{c["id"]}']
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    c=json.loads(pathlib.Path(sys.argv[1]).read_text().splitlines()[0]);p=pathlib.Path(sys.argv[2]);p.write_text('import NGramMask\nimport NormalizedPrefixAudit\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole\n'+emit(c,int(sys.argv[3]) if len(sys.argv)>3 else 16))

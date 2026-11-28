"""Generate independently checked subtrie closure proofs for an untrusted ngram witness."""
import json,sys
from pathlib import Path
from functools import lru_cache

def dag(c):
    k=c['k']; mask=(1<<(2*k))-1; rows=[[] for _ in range(12)]
    for s in c['states']: rows[s>>(2*k)].append(s&mask)
    ids={}; nodes=[]; expanded=0
    def visit(xs):
        nonlocal expanded
        expanded+=1
        if not xs:return 0
        if xs==[0]:return 1
        p=(visit([x//2 for x in xs if x%2==0]),visit([x//2 for x in xs if x%2]))
        if p not in ids:ids[p]=len(nodes)+2;nodes.append(p)
        return ids[p]
    roots=[visit(xs) for xs in rows]
    return nodes,roots,expanded

inp,ident,out=sys.argv[1:4]; cap=int(sys.argv[4]) if len(sys.argv)>4 else 32
i=int(ident);c=next(json.loads(s) for s in Path(inp).open() if json.loads(s)['id']==i)
assert c['type']=='ng'
nodes,roots,expanded=dag(c); k=c['k']; fuel=2*k+1
bits=(len(nodes)+1).bit_length(); stride=16; chunks=[]
for j in range(0,len(nodes),stride):
    chunks.append(sum((a+(b<<bits))<<(2*bits*x) for x,(a,b) in enumerate(nodes[j:j+stride])))
array=lambda xs:'#['+','.join(map(str,xs))+']'
left,right=[sum(v<<(2*x) for x,v in e) for e in c['edges']]
lines=['import NormalizedPrefixAudit','import D1SplitDAG','set_option maxHeartbeats 0','set_option maxRecDepth 100000','open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent6NormalizedPrefix BB6.Agent6PackedDAGTrie BB6.Agent6SplitDAG',f'namespace H{i}',f'def ctr : PartialMachine := FAR.fromCodes {array(c["p"])[1:]}',f'def cert : DAGCert := ⟨{k-1},{hex(left)},{hex(right)},{fuel},packedNodes {bits} {stride} {array(map(hex,chunks))},{array(roots)}⟩']
@lru_cache(None)
def count(n):return n if n<2 else sum(map(count,nodes[n-2]))
serial=0
for row,root in enumerate(roots):
    q,a=divmod(row,2); a='true' if a else 'false'; f=f'f{row}'
    lines.append(f'def {f} := rowCheck ctr cert {q} {a}')
    def emit(n,d,base,step):
        global serial
        name=f't{serial}';serial+=1
        typ=f'allFrom cert.nodes {d} {n} {base} {step} {f} = true'
        if d==0 or count(n)<=cap:
            lines.append(f'theorem {name} : {typ} := by decide +kernel')
        else:
            l,r=nodes[n-2]; nl=emit(l,d-1,base,2*step); nr=emit(r,d-1,base+step,2*step)
            lines.append(f'theorem {name} : {typ} := join cert.nodes {d-1} {n} {base} {step} {f} {l} {r} (by decide) (by decide) (by decide +kernel) {nl} {nr}')
        return name
    nm=emit(root,fuel,0,1)
    lines.append(f'theorem row{row} : checkRows ctr cert {q} {a} = true := {nm}')
lines+=['theorem rowsOK (q : Fin 6) (a : Bool) : checkRows ctr cert q a = true := by','  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega','  rcases hq with h|h|h|h|h|h <;> subst q <;> cases a <;> first '+ ' | '.join(['']+[f'exact row{r}' for r in range(12)]),'theorem never (m : Machine) (hm : compatible ctr m) : NeverHalts m := never_of_rows ctr cert (by decide +kernel) rowsOK m hm','#print axioms never',f'end H{i}']
Path(out).write_text('\n'.join(lines)+'\n')
print('states',len(c['states']),'expanded',expanded,'DAG',len(nodes)+2,'subproofs',serial,'max leaf cap',cap)

"""Emit standalone kernel-checkable TwoSidedAutomata certificates.
Run from the repository root:
python im-results/agent18-raw36-d104/emit.py INPUT.tsv OUTPUT_PREFIX
INPUT rows are exact table and JSON structured parameters, separated by tab.
The source generator does not constitute an accepted proof; compile each emitted
module against the original repository dependency closure.
"""
from pathlib import Path
import sys,json,re
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"agent7-raw36-b1le"))
from stack_candidates import replay
A='BB6.Agent4Automata'
def trie(xs):
    if not xs:return '.empty'
    if xs==[0]:return '.leaf'
    return '(.branch '+trie([x//2 for x in xs if x%2==0])+' '+trie([x//2 for x in xs if x%2==1])+')'
def emit(i,t,v):
    flat=t.replace('_','')
    p=tuple(flat[j:j+3] for j in range(0,36,3));ok,n,E,S,D,T=replay(p,v);bit=lambda b:str(bool(b)).lower()
    def stack(d):
        es=','.join('['+','.join(f'({bit(b)},{j})' for b,j in sorted(E[d][k]))+']' for k in range(len(T[d])))
        ps=','.join(f'({D[d].get((k,0),0)},{D[d].get((k,1),0)})' for k in range(len(T[d])))
        return f'⟨#[{es}],#[{ps}]⟩'
    rows=[trie(sorted(r+len(T[1])*l for q,a,l,r in S if q==j//2 and a==j%2)) for j in range(12)]
    codes=[24 if x=='---' else (ord(x[2])-65)*4+2*int(x[0])+(x[1]=='R') for x in p]
    lines=[f'namespace M{i}',f'def table : PartialMachine := FAR.fromCodes {codes}',f'def cert : {A}.Cert := ⟨{stack(0)},{stack(1)},#[{",".join(rows)}]⟩']
    for j in range(12):
        q,a=j//2,bit(j%2)
        lines.append(f'theorem row{j} : ({A}.row cert ({q}:Fin 6) {a}).all (fun i => {A}.stateStepOK table cert ({q}:Fin 6) {a} (i/cert.right.edges.size) (i%cert.right.edges.size)) = true := by decide')
    lines.append(f'theorem rows_checked : (List.finRange 6).all (fun q => BB6.Agent1NGram.bits.all (fun a => ({A}.row cert q a).all (fun i => {A}.stateStepOK table cert q a (i/cert.right.edges.size) (i%cert.right.edges.size)))) = true := by\n  simp [BB6.Agent1NGram.bits,List.finRange,'+','.join(f'row{j}' for j in range(12))+']')
    lines.append(f'theorem checked : {A}.check table cert = true := by\n  unfold {A}.check\n  rw [rows_checked]\n  rfl')
    lines.append(f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := {A}.never table cert checked m hm\n#print axioms never\nend M{i}')
    return '\n'.join(lines),n,tuple(map(len,T))
def main():
    stem=Path(sys.argv[2]).name
    assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',stem),stem
    ns=f'BB6.Agent18D104.{stem}'
    rows=[(t,json.loads(v)) for t,v in (x.split('\t') for x in Path(sys.argv[1]).read_text().splitlines())]
    for i,(t,v) in enumerate(rows):
        source,n,shape=emit(i,t,v);print(i,t,n,shape,flush=True)
        Path(sys.argv[2]+f'{i:02}.lean').write_text('import TwoSidedAutomata\nimport FARCheck\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace '+ns+'\nopen BB6Coverage\n'+source+'\nend '+ns+'\n')
if __name__=='__main__':main()

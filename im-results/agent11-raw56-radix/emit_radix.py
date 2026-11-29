"""Generate a kernel-checkable radix BiDFA from an untrusted DFA witness."""
import base64
import gzip
import hashlib
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'agent32-raw59'))
from emit_rungram import witness, trie, arr, bs


def radix(m):
    if not m:
        return '.empty'
    if set(m) == {0}:
        return f'(.leaf {m[0]})'
    return '(.branch ' + radix({i//2:v for i,v in m.items() if i%2==0}) + ' ' + radix({i//2:v for i,v in m.items() if i%2}) + ')'


def emit(table, dl, dr, outfile, ns):
    es, S = witness(table, dl, dr)
    counts = len(S), sum(len(v) for e in es for v in e.values())
    print(*counts)
    out = ['import RadixBiDFA','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent11RadixBiDFA','def table : PartialMachine := fun s =>','  match s.1.val,s.2 with']
    p = table.replace('_','')
    for j in range(12):
        m = p[3*j:3*j+3]
        if m != '---':
            out.append(f'  | {j//2},{bs(j%2)} => some (some ⟨{bs(m[0]=="1")},{bs(m[1]=="R")},{ord(m[2])-65}⟩)')
    out.append('  | _,_ => none')
    for name,d,esd in zip(['leftGraph','rightGraph'],[dl,dr],es):
        pred = radix({x:'['+','.join(f'({bs(b)},{y})' for b,y in sorted(esd[x]))+']' for x in esd if esd[x]})
        out.append(f'def {name} : Graph := ⟨{radix({i:str(v) for i,v in enumerate(d) if v})},{pred}⟩')
    rs = defaultdict(set)
    for q,a,l,r in S:
        rs[q*2+a,l].add(r)
    for s in range(12):
        out.append(f'def row{s} : Radix Trie := '+radix({l:trie(rs[s,l]) for l in range(len(dl)//2) if rs[s,l]}))
    out.append('def cert : BB6.Agent11RadixBiDFA.Cert := ⟨leftGraph,rightGraph,'+arr(f'row{s}' for s in range(12))+'⟩')
    for s in range(12):
        out.append(f'theorem row_checked{s} : rowCheck table cert {s//2} {bs(s%2)} = true := by decide')
    out.extend(['theorem checked : check table cert = true := by','  apply check_of_rows','  · decide','  · decide','  · decide','  · intro q a','    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega','    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a',*[f'    · exact row_checked{s}' for s in range(12)],'theorem live_all (n : Nat) : ∃ z, run0 table n ⟨0,[],[]⟩ = some z := by','  obtain ⟨z,hz,_⟩ := live checked (inv_start checked) n','  exact ⟨z,hz⟩','theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent11RadixBiDFA.never table cert checked m hm','#print axioms never','#print axioms live_all',f'end {ns}'])
    Path(outfile).write_text('\n'.join(out)+'\n',encoding='utf-8')
    return counts


if __name__ == '__main__':
    payload = gzip.decompress(base64.b64decode((HERE / '16169.txt.gz.b64').read_text()))
    assert hashlib.sha256(payload).hexdigest() == '147dcefd17f38ef53fd2c30516d82ffe1d4c2bf65aa607d2bac2461488e98786'
    tokens = iter(map(int, payload.split()))
    dfa = []
    for _ in range(2):
        n = next(tokens)
        dfa.append([next(tokens) for _ in range(2*n)])
    assert next(tokens, None) is None
    assert emit('1RB1RF_1RC0RE_0RD0RA_1LD1LE_1LB0LE_---1RB', *dfa, sys.argv[1], 'BB6.Agent11Raw56.Radix16169') == (7362,1017)

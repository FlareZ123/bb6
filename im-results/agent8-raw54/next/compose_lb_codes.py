#!/usr/bin/env python3
"""Generate a factored 0LB proof bank: small exact source-key checks,
separate numeric roster reconciliation, and opaque Cover composition.
All Python-derived codes are untrusted; Lean checks the exact keys of each
source bank, and independently reconciles the complete numeric roster.
"""
import ast, base64, hashlib, lzma, re, struct, sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
B = 2_000_000
NS = 'BB6.Agent8Raw54'
ROSTER_HASH = '9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d'
STACK_HASH = 'a6ef5eab7a810130947e1b791b0cbf86789a283e33fd1e0661a54c4213676b93'
TABLE = re.compile(r'(?:(?:[01][LR][A-F]|---){2}_){5}(?:[01][LR][A-F]|---){2}')
HEADER = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'

def check_hash(data, expected):
    assert hashlib.sha256(data).hexdigest() == expected
    return data

def constant(file, name):
    for node in ast.parse(file.read_text()).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return ast.literal_eval(node.value)
    raise ValueError((file, name))

def encode(table):
    assert TABLE.fullmatch(table), table
    s = table.replace('_', '')
    digits = [24 if v == '---' else int(v[0])*12+6*(v[1]=='R')+ord(v[2])-65
              for v in (s[i:i+3] for i in range(0,36,3))]
    return sum((v+1)*27**i for i,v in enumerate(digits))

def groups(roster, generated):
    specs = []
    def add(module, rows, fixed=False):
        assert rows and (generated/(module+'.lean')).is_file(), module
        ns = NS+'.'+module
        specs.append((module, ns+'.keys', ns+'.covered'+('' if fixed else ' '+str(B)), rows))
    def commented(module):
        source = (generated/(module+'.lean')).read_text()
        return [line[3:] for line in source.splitlines() if line.startswith('-- ') and TABLE.fullmatch(line[3:])]
    for stem,n,count in [('Raw54ZeroLBCegis',53,833),('Raw54ZeroLBSweep',132,1575)]:
        start = len(specs)
        for i in range(n):
            module = f'{stem}{i:04d}'
            add(module, commented(module))
        assert sum(len(x[3]) for x in specs[start:]) == count
    packed = check_hash(lzma.decompress(base64.b64decode(constant(HERE/'replay_zero_lb_stack.py','ANCHORS'))), STACK_HASH)
    stack = sorted(struct.iter_unpack('<HBBBBB', packed), key=lambda x: x[1])
    assert len(stack)==146 and len({x[1] for x in stack})==146
    for idx,i,*_ in stack:
        module = f'Raw54ZeroLB{"Packed" if i in (137,147) else "Stack"}{i:04d}'
        add(module,[roster[idx]])
    finite = constant(HERE/'replay_zero_lb_finite.py','ANCHORS')
    assert len(finite)==20
    for i,(idx,_) in enumerate(finite):
        module = 'Raw54ZeroLBMacro13' if i==15 else 'Raw54ZeroLBMacro98' if i==19 else f'Raw54ZeroLBFinite{i:04d}'
        add(module,[roster[idx]],fixed=True)
    hard = [(2273,'Raw54M2273','BB6Coverage.Agent28Raw54M2273'),(2415,'Raw54M2415','BB6Coverage.Agent28Raw54M2415')]
    for idx,module,ns in hard:
        specs.append((module, f'[key {ns}.table]', f'consCovered (Cover.leaf {ns}.table (fun m hm => weighted_never {B} m ({ns}.never m hm))) (emptyCovered {B})', [roster[idx]]))
    assert len(specs)==353, len(specs)
    assert Counter(t for _,_,_,ts in specs for t in ts)==Counter(roster)
    return specs

def emit(roster_path, generated):
    roster = check_hash(roster_path.read_bytes(), ROSTER_HASH).decode().splitlines()
    assert len(roster)==len(set(roster))==2576
    specs = groups(roster,generated)
    data = ['import Raw54SortedKeys\n',HEADER,f'namespace {NS}.LBCodeData\nopen {NS}.SortedKeys\n']
    names = []
    for i,(_,_,_,rows) in enumerate(specs):
        name = f'c{i:04d}'; names.append(name)
        data.append(f'def {name} : List Nat := {sorted(map(encode,rows))}\n')
    data += [f'def groups : List (List Nat) := [{",".join(names)}]\n',
             f'def censusCodes : List Nat := {sorted(map(encode,roster))}\n',
             f'theorem exactRoster : mergePasses {len(specs).bit_length()} groups = censusCodes := by decide +kernel\n',
             'theorem count : censusCodes.length = 2576 := by decide +kernel\n#print axioms exactRoster\n',f'end {NS}.LBCodeData\n']
    (generated/'Raw54LBCodeData.lean').write_text(''.join(data))
    modules=[]
    for i,(module,keys,proof,_) in enumerate(specs):
        name=f'Raw54LBCodeProof{i:04d}'; modules.append(name)
        s = f'''import Raw54CodeCovered
import Raw54LBCodeData
import {module}
{HEADER}namespace {NS}.{name}
open BB6Coverage BB6.Agent13BlankDelay {NS}.OneRDGraft {NS}.SortedKeys {NS}.CodeCovered
open {NS}.LBCodeData

theorem code_eq : sortedCodes ({keys}) = c{i:04d} := by decide +kernel
theorem covered : CoveredCodes {B} c{i:04d} := ofSorted code_eq ({proof})
#print axioms covered
end {NS}.{name}
'''
        (generated/(name+'.lean')).write_text(s)
    s = ''.join('import '+m+'\n' for m in modules)+HEADER+f'namespace {NS}.LBResidualClosed\nopen {NS}.CodeCovered {NS}.LBCodeData\n'
    s+=f'theorem flatCovered : CoveredCodes {B} groups.flatten :=\n  '+''.join(f'consLists {m}.covered (' for m in modules)+f'empty {B}'+')'*len(modules)+'\n'
    s+=f'''theorem coveredCodes : CoveredCodes {B} censusCodes := by
  rw [← exactRoster]
  exact mergePassesCovered {len(specs).bit_length()} groups flatCovered
#print axioms coveredCodes
end {NS}.LBResidualClosed
'''
    (generated/'Raw54LBResidualClosed.lean').write_text(s)
    print(f'Prepared {len(specs)} bank-specific code checks for {len(roster)} exact residuals',flush=True)

if __name__=='__main__':
    emit(Path(sys.argv[1]),Path(sys.argv[2]))

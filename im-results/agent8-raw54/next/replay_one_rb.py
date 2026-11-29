#!/usr/bin/env python3
"""Replay all 272 1RB residuals from compact deterministic recipes.
Discovery-only census and untrusted generators; Lean verifies every proof and
checks exact encoded key equality against the frozen residual roster."""
import base64,hashlib,json,lzma,struct,subprocess,sys
from pathlib import Path
from collections import Counter
from compose_lb_codes import encode,TABLE,HEADER
from replay_zero_lb_sweep import replay as sweep_replay
from replay_zero_lb_stack import emit as stack_emit,check as stack_check
from emit_sweep_keys import emit as sweep_emit
from emit_far import emit as far_emit
HERE=Path(__file__).resolve().parent
NS='BB6.Agent8Raw54'
PARENT='1RB---_1RC---_0RD---_1LD0LE_---1RB_------'

def run(*cmd,**kw):
    subprocess.run([str(x) for x in cmd],check=True,**kw)

def compose(roster,g):
    specs=[]
    for p in sorted(g.glob('Raw54OneRB*.lean')):
        rows=[x[3:] for x in p.read_text().splitlines() if x.startswith('-- ') and TABLE.fullmatch(x[3:])]
        assert rows,p
        specs.append((p.stem,rows))
    assert Counter(t for _,ts in specs for t in ts)==Counter(roster)
    a=['import Raw54SortedKeys\n',HEADER,f'namespace {NS}.RBCodeData\nopen {NS}.SortedKeys\n'];names=[]
    for i,(_,rows) in enumerate(specs):
        name=f'c{i:04d}';names.append(name)
        a.append(f'def {name} : List Nat := {sorted(map(encode,rows))}\n')
    a += [f'def groups : List (List Nat) := [{",".join(names)}]\n',
          f'def censusCodes : List Nat := {sorted(map(encode,roster))}\n',
          f'theorem exactRoster : mergePasses {len(specs).bit_length()} groups = censusCodes := by decide +kernel\n',
          'theorem count : censusCodes.length = 272 := by decide +kernel\n#print axioms exactRoster\n',
          f'end {NS}.RBCodeData\n']
    (g/'Raw54RBCodeData.lean').write_text(''.join(a))
    mods=[]
    for i,(m,_) in enumerate(specs):
        name=f'Raw54RBCodeProof{i:04d}';mods.append(name)
        (g/(name+'.lean')).write_text(f'import Raw54CodeCovered\nimport Raw54RBCodeData\nimport {m}\n{HEADER}namespace {NS}.{name}\nopen BB6Coverage BB6.Agent13BlankDelay {NS}.OneRDGraft {NS}.SortedKeys {NS}.CodeCovered\nopen {NS}.RBCodeData\ntheorem code_eq : sortedCodes {NS}.{m}.keys = c{i:04d} := by decide +kernel\ntheorem covered (B : Nat) : CoveredCodes B c{i:04d} := ofSorted code_eq ({NS}.{m}.covered B)\n#print axioms covered\nend {NS}.{name}\n')
    s=''.join(f'import {m}\n' for m in mods)+HEADER+f'namespace {NS}.RBResidualClosed\nopen {NS}.CodeCovered {NS}.RBCodeData\ntheorem flatCovered (B : Nat) : CoveredCodes B groups.flatten :=\n  '+''.join(f'consLists ({m}.covered B) (' for m in mods)+'empty B'+')'*len(mods)+f'\ntheorem coveredCodes (B : Nat) : CoveredCodes B censusCodes := by\n  rw [← exactRoster]\n  exact mergePassesCovered {len(specs).bit_length()} groups (flatCovered B)\n#print axioms coveredCodes\nend {NS}.RBResidualClosed\n'
    (g/'Raw54RBResidualClosed.lean').write_text(s)

def main(out):
    out=out.resolve();out.mkdir(parents=True,exist_ok=True)
    g=out/'generated';g.mkdir(exist_ok=True)
    r=json.loads((HERE/'one-rb-recipes.json').read_text())
    unpack=lambda k:lzma.decompress(base64.b64decode(r[k]))
    bank=unpack('bank_xz_b64');assert hashlib.sha256(bank).hexdigest()==r['bank_sha256'];(out/'bank.txt').write_bytes(bank)
    run('g++','-O3','-std=c++17',HERE.parent/'oneRD_pruned_far.cpp','-o',out/'census')
    run(out/'census',PARENT,out/'bank.txt','--simulate-first',cwd=out)
    raw=(out/'open.txt').read_bytes();assert hashlib.sha256(raw).hexdigest()==r['roster_sha256']
    roster=raw.decode().splitlines();assert len(roster)==len(set(roster))==272
    rows=[dict(id=i,**sweep_replay(roster[i],t,b,s)) for i,t,b,s in struct.iter_unpack('<HHHH',unpack('sweep_hhhh_xz_b64'))]
    assert len(rows)==237
    sweep_emit(rows,g,12,'Raw54OneRBSweep')
    far_emit(HERE/'one-rb-far.tsv',g,8,'Raw54OneRBFAR')
    run('g++','-O3','-std=c++17',HERE/'zero_lb_stack.cpp','-o',out/'stack')
    for i,(table,*params) in enumerate(r['stack']):
        f=out/f'hard{i}.json'
        run(out/'stack',table,*params,f)
        c=json.loads(f.read_text());stack_check(c,table)
        m=f'Raw54OneRBStack{i:04d}';stack_emit(table,c,g,m)
        p=g/(m+'.lean');p.write_text('-- '+table+'\n'+p.read_text())
    compose(roster,g)
    print('272 exact residual keys and 28 proof banks emitted',flush=True)
if __name__=='__main__':main(Path(sys.argv[1]))

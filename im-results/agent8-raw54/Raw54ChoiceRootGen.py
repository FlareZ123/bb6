#!/usr/bin/env python3
"""Generate the top-level eleven-child conditional and final composition.
Usage: Raw54ChoiceRootGen.py tree.json Raw54OneRDBank.lean OUT_DIR
"""
from pathlib import Path
import sys,json,re,ast
from Raw54OneRDFARBankGen import codes,partial,masks
def emit(tree,bank_path,out):
    t=json.loads(tree.read_text())
    bank=[(r=='true',int(d),ast.literal_eval(a)) for r,d,a in re.findall(r'⟨(true|false),(\d+),by decide,(\[.*?\])⟩',bank_path.read_text())]
    p=codes('1RB---_1RC---_0RD---_1LD0LE_---1RD_------')
    assert t[:3]==['split',9,8]
    heavy=[i for i,k in enumerate(t[3]) if k[0]=='split']
    assert heavy==[0,5,6,7,11,12,13,17,18,19,23]
    s='''import Raw54FARQuick
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ChoiceRoot
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.OneRDBankAudit BB6.Agent8Raw54.FARQuick
'''
    s+=f'def p : PartialMachine := {partial(p)}\n'
    for i,k in enumerate(t[3]):
        w,r,q=i//12,i%12>=6,i%6
        s+=f'def p{i:02d} := refine p (4,false) (some ⟨{str(bool(w)).lower()},{str(r).lower()},{q}⟩)\n'
        if i in heavy: continue
        assert k[0]=='far'; rev,d,raw=bank[k[1]]
        r0,r1,z=masks(p[:8]+[i]+p[9:],raw,rev); rev=str(rev).lower()
        s+=f'def c{i:02d} : FAR.Data {d} := ⟨0,{raw},{r0},{r1},{z}⟩\ntheorem check{i:02d} : quickValid c{i:02d} (if {rev} then reflectPartial p{i:02d} else p{i:02d}) = true := by decide +kernel\ntheorem cover{i:02d} : Cover (WeightedBound 100000) p{i:02d} :=\n  Cover.leaf p{i:02d} (fun m hm => weighted_never 100000 m (farSoundQuick p{i:02d} {rev} c{i:02d} check{i:02d} m hm))\n'
    s+='theorem root '+ ' '.join(f'(h{i:02d} : Cover (WeightedBound 100000) p{i:02d})' for i in heavy)+' : Cover (WeightedBound 100000) p := by\n'
    s+='''  apply splitAt (a := 1006) (n := 9) (s := (4,false)) (by decide) (by decide +kernel) (by decide +kernel)
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r
'''
    for i in (12*w+6*r+q for q in range(6) for w in range(2) for r in range(2)):
        s+=f'  · exact {"h" if i in heavy else "cover"}{i:02d}\n'
    s+='#print axioms root\nend BB6.Agent8Raw54.ChoiceRoot\n'
    out.mkdir(parents=True,exist_ok=True)
    (out/'Raw54ChoiceRoot.lean').write_text(s)
    header='''set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ChoiceRootClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedSubset
open BB6.Agent8Raw54.ChoiceBranches BB6.Agent8Raw54.ChoiceRoot BB6.Agent8Raw54.ResidualLedger
'''
    def has_open(t):
        return t[0]=='open' or (t[0]=='split' and any(map(has_open,t[3])))
    for i in heavy:
        b=f'Raw54ChoiceBranch{i:02d}'
        s='import Raw54ChoiceRoot\nimport Raw54ResidualLedger\nimport Raw54SortedSubset\n'+f'import {b}\n'+header
        if has_open(t[3][i]):
            s+=f'theorem subset{i:02d} : includedSorted {b}.keys ResidualLedger.keys = true := by decide +kernel\ntheorem cover{i:02d} : Cover (WeightedBound 100000) ChoiceRoot.p{i:02d} :=\n  transportCover (q := {b}.p) (Nat.le_refl 100000) (by decide +kernel) ({b}.coverWith (by decide) (checkedSortedSubset subset{i:02d} ResidualLedger.covered))\n'
        else:
            s+=f'theorem cover{i:02d} : Cover (WeightedBound 100000) ChoiceRoot.p{i:02d} :=\n  transportCover (q := {b}.p) (a := 1006) (by decide) (by decide +kernel) {b}.cover\n'
        s+=f'#print axioms cover{i:02d}\nend BB6.Agent8Raw54.ChoiceRootClosed\n'
        (out/f'Raw54ChoiceRootJoin{i:02d}.lean').write_text(s)
    s=''.join(f'import Raw54ChoiceRootJoin{i:02d}\n' for i in heavy)+header
    s+='theorem cover : Cover (WeightedBound 100000) ChoiceRoot.p :=\n  ChoiceRoot.root '+' '.join(f'cover{i:02d}' for i in heavy)+'\n#print axioms cover\nend BB6.Agent8Raw54.ChoiceRootClosed\n'
    (out/'Raw54ChoiceRootClosed.lean').write_text(s)
if __name__=='__main__': emit(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]))

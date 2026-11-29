"""Materialize all proof-generating sources for the Box27 12/17 child."""
from pathlib import Path
import json,sys
import sweep_synth as s
ROWS=[tuple(r) for r in json.loads(Path(__file__).with_name("d12v17_rows.json").read_text())]

def emit_bank(out):
    out=Path(out)
    out.mkdir(parents=True,exist_ok=True)
    proof=s.HEADER
    for i,row in enumerate(ROWS[:18]):
        res,_,_=s.solve(row,1 if i<16 else 2)
        if res is None:raise ValueError(("unresolved sweep",row))
        proof+=s.emit(row,res,i)
    (out/'Box27LinearSweeps.lean').write_text(proof+'end BB6.Agent49.Box27LinearSweeps\n')
    prefix="BB6.Agent49."
    pairs=[(f"Box27LinearSweeps.R{i:03d}.p",f"Box27LinearSweeps.R{i:03d}.never") for i in range(18)]
    for v in ("slowZero","slowOne","fastOne"):
        pairs.append((f"Box27D12V17Counter.p .{v}",f"Box27D12V17Counter.never .{v}"))
    for b in ("false","true"):
        pairs.append((f"Box27D12V17NestedF.p {b}",f"Box27D12V17NestedF.never {b}"))
    pairs.append(("Box27D12V17Constant.R000.p","Box27D12V17Constant.R000.never"))
    for b in ("false","true"):
        pairs.append((f"Box27D12V17Phases.p {b}",f"Box27D12V17Phases.never {b}"))
    assert len(pairs)==len(ROWS)==26
    extra=[]
    for p,h in pairs:
        x=f"fromNever B ({prefix+p}) ({prefix+h})"
        extra.extend([x,f"conjugate B ({x})"])
    src='''import Box27ReturnBank
import Box27LinearSweeps
import Box27D12V17Counter
import Box27D12V17NestedF
import Box27D12V17Constant
import Box27D12V17Phases
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V17Bank
open BB6Coverage BB6.Agent49.Box27ProofBank

def bank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[
'''
    src+="  "+",\n  ".join(extra)+'''\n]

def known (B : Nat) : Array PartialMachine := tables B (bank B)

theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h

#print axioms knownGood
end BB6.Agent49.Box27D12V17Bank
'''
    (out/'Box27D12V17Bank.lean').write_text(src)

if __name__=='__main__':emit_bank(sys.argv[1])

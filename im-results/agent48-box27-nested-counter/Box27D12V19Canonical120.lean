import Box27CanonicalD12Reduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48.Box27D12V19Canonical120
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier
open BB6.Agent49.Box27CanonicalD12Reduction

/-- Remove the now-dischargeable D0=12,D1=19 child from the 121-key residual. -/
def remaining120 (d v : Fin 25) : Bool :=
  remaining121 d v && !decide (d = 12 ∧ v = 19)

theorem twelveNineteenWasResidual : remaining121 12 19 = true := by decide
theorem twelveNineteenRemoved : remaining120 12 19 = false := by decide
theorem remainingCount120 :
    (canonicalKeys.filter (fun (d,v) => remaining120 d v)).length = 120 := by
  decide

/-- Once a D0=12,D1=19 child bound is supplied, the fixed Raw10 Box27
parent Cover is equivalent to the remaining 120 canonical child Covers. -/
theorem cover_iff_remaining120 (B B19 : Nat)
    (hB : max 423 B19 ≤ B)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18)
    (h20 : ChildBound 255 12 20)
    (h03 : ChildBound 423 12 3) (h17 : ChildBound 391 12 17)
    (h19 : ChildBound B19 12 19) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining120 d v = true → ChildBound B d v) := by
  constructor
  · intro h d v hc m hm
    exact h m hm.1
  · intro h
    apply (cover_iff_remaining121 B (by omega)
      h02 h04 h18 h1418 h20 h03 h17).2
    intro d v hc
    by_cases he : d = 12 ∧ v = 19
    · rcases he with ⟨rfl, rfl⟩
      exact liftBound B B19 (by omega) 12 19 h19
    · exact h d v (by simp [remaining120, hc, he])

#print axioms twelveNineteenWasResidual
#print axioms remainingCount120
#print axioms cover_iff_remaining120
end BB6.Agent48.Box27D12V19Canonical120

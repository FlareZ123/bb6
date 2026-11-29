import F368Packed302
import F368Packed302Conditional
namespace F368.Grammar.RunPacked

/-- Conditional decision with the finite cap302 closure fully discharged.
    The authentic all-time clean-boundary valuation premise remains open. -/
theorem packed302_nonhalt (B : PackedCleanValuationBound) :
    ∀ n, (run n (a blank blank)).isSome = true :=
  packed_valuation_nonhalt packed302_safe B

theorem packed302_completion (B : PackedCleanValuationBound)
    (m : BB6.Coverage.SimpleMachine) (hm : completion m) :
    ∀ n, (BB6.Coverage.run (BB6.Coverage.tick m) n).isSome = true :=
  packed_valuation_completion packed302_safe B m hm

#print axioms packed302_nonhalt
#print axioms packed302_completion
end F368.Grammar.RunPacked

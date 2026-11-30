import Raw55LongQuery

namespace BB6.Agent9Raw55IndexedLongQuery
open BB6Coverage BB6.Agent16PackedZip

/-- Fix all run indices before elaboration: the result uses the literal total,
    not an inferred sum that can make unification reduce a 40,000-step run. -/
theorem append_at (p : PartialMachine) (n k total : Nat) (z x y : Packed)
    (ht : n+k = total)
    (a : prun p n z = some x) (b : prun p k x = some y) :
    prun p total z = some y := by
  rw [← ht]
  exact BB6.Agent9Raw55LongQuery.append a b

#print axioms append_at
end BB6.Agent9Raw55IndexedLongQuery

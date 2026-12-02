import Raw46RootAt
import Raw46OneLBData
import Raw46C1RBData
import Raw46_0Ra
import Raw46_1Rb
import Raw46Packed0REJoin
import Raw46Packed1RAJoin

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent12Raw46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- Monotonicity at the weighted (not merely raw-step) score. -/
theorem packed_lift {a b : Nat} {m : Machine}
    (hab : a ≤ b) (h : WeightedBound a m) : WeightedBound b m := by
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) hab

/-- Only the four still-open canonical children; the 0RE and 1RA
cut frontiers are eliminated, not passed as hypotheses. -/
def packedResidual : List Move :=
  unresolved.filter (fun mv => decide
    (mv ≠ ⟨false,true,0⟩ ∧ mv ≠ ⟨false,true,1⟩ ∧
     mv ≠ ⟨false,true,4⟩ ∧ mv ≠ ⟨true,false,1⟩ ∧
     mv ≠ ⟨true,true,0⟩ ∧ mv ≠ ⟨true,true,1⟩))

theorem packedResidual_exact : packedResidual =
    [⟨false,false,4⟩, ⟨true,false,0⟩, ⟨true,false,4⟩, ⟨true,true,4⟩] := by
  decide

theorem packedResidual_length : packedResidual.length = 4 := by decide

theorem weighted_of_packed_four
    (h : ∀ mv ∈ packedResidual, ∀ m,
      compatible (child mv) m → WeightedBound 120000 m) :
    ∀ m, compatible parent m → WeightedBound 120000 m := by
  apply weighted_of_children_at 120000 (by decide)
  intro mv hmv m hm
  by_cases h0ra : mv = ⟨false,true,0⟩
  · subst mv
    exact packed_lift (by decide : 7014 ≤ 120000)
      (BB6.Agent1Raw46_0Ra.parent_cover.sound m hm)
  by_cases h0rb : mv = ⟨false,true,1⟩
  · subst mv
    exact packed_lift (by decide : 179 ≤ 120000)
      (BB6.Agent10Raw46C1RB.cover.sound m hm)
  by_cases h0re : mv = ⟨false,true,4⟩
  · subst mv
    exact BB6.Agent12Raw46Packed0RE.cover.sound m hm
  by_cases h1lb : mv = ⟨true,false,1⟩
  · subst mv
    exact packed_lift (by decide : 2135 ≤ 120000)
      (BB6.Agent12Raw46OneLB.cover.sound m hm)
  by_cases h1ra : mv = ⟨true,true,0⟩
  · subst mv
    exact BB6.Agent12Raw46Packed1RA.cover.sound m hm
  by_cases h1rb : mv = ⟨true,true,1⟩
  · subst mv
    exact packed_lift (by decide : 7014 ≤ 120000)
      (BB6.Agent1Raw46_1Rb.parent_cover.sound m hm)
  · exact h mv (by simpa [packedResidual, h0ra, h0rb, h0re, h1lb, h1ra, h1rb] using hmv) m hm

/-- Raw46 root at a uniform weighted bound 120000 with exactly four
remaining whole-child Cover premises. -/
theorem cover_of_packed_four
    (h : ∀ mv ∈ packedResidual, Cover (WeightedBound 120000) (child mv)) :
    Cover (WeightedBound 120000) parent :=
  .leaf parent (weighted_of_packed_four (fun mv hm => (h mv hm).sound))

#check BB6.Agent12Raw46Packed0RE.cover
#check BB6.Agent12Raw46Packed1RA.cover
#check packedResidual_exact
#check cover_of_packed_four
#print axioms BB6.Agent12Raw46Packed0RE.cover
#print axioms BB6.Agent12Raw46Packed1RA.cover
#print axioms packedResidual_exact
#print axioms cover_of_packed_four

end BB6.Agent12Raw46

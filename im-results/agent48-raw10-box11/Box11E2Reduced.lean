import Box11E2Triple
import E2B4Reduced
import E2B20Reduced
import E2B24Reduced

namespace BB6.Agent48Box11E2Reduced
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxHeartbeats 0

def residualCodes : List (Array Nat) :=
  BB6.Agent48E2B4Reduced.residualCodes ++ BB6.Agent48E2B20Reduced.residualCodes

theorem residual_count : residualCodes.length = 17 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel

/-- Only 17 exact single-hole cylinders remain. A residual may have any
    certified weighted bound up to B; do not constrain it to the old finite
    traversal threshold. If no residual is compatible, the local premise
    is vacuous. -/
theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  classical
  by_cases hit : ∃ ds ∈ residualCodes, compatible (fromCodes ds) m
  · obtain ⟨ds,hd,hp⟩ := hit
    exact hres ds hd hp
  · have h4 : ResidualH 3498 BB6.Agent48E2B4Reduced.residualCodes m := by
      intro ds hd hp
      exact False.elim (hit ⟨ds,List.mem_append_left _ hd,hp⟩)
    have h20 : ResidualH 17032 BB6.Agent48E2B20Reduced.residualCodes m := by
      intro ds hd hp
      exact False.elim (hit ⟨ds,List.mem_append_right _ hd,hp⟩)
    apply BB6.Agent48Box11E2Triple.source_weighted B hB m hm he
    intro b hb hq k d hk hd
    simp only [BB6.Agent48Box11E2Triple.remainingB1,List.mem_cons,List.mem_nil_iff,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact Nat.le_trans (BB6.Agent48E2B4Reduced.source_weighted m hm he hq h4 k d hk hd)
        (Nat.le_trans (by decide : 3503 ≤ 27053) hB)
    · exact Nat.le_trans (BB6.Agent48E2B20Reduced.source_weighted m hm he hq h20 k d hk hd)
        (Nat.le_trans (by decide : 17037 ≤ 27053) hB)
    · exact Nat.le_trans (BB6.Agent48E2B24Reduced.source_weighted m hm he hq k d hk hd)
        (Nat.le_trans (by decide : 11691 ≤ 27053) hB)

#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2Reduced

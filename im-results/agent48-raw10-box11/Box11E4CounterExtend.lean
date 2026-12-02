import Box11E4Extend
import E4B2Full
import E4B4Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4CounterExtend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent48Box11E4Extend
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)

def cap : Nat := BB6.Agent48E4B2Full.cap
def consumed : List Nat := [2,4]
def remaining (tree : Tree) : List (Array Nat) :=
  (nextResiduals tree).filter fun ds => !(extraCheck consumed ds)

theorem cap_ge_19721 : 19721 ≤ cap := BB6.Agent48E4B2Full.cap_ge_small

/-- Consume the two whole-child Covers directly at the existing E4 frontier.
    The old finite clock is retained, and the large counter bound is used only
    for monotonicity of the final score. No counter trajectory or tree replay. -/
theorem source_weighted (B : Nat) (hB : cap ≤ B) (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hr : ∀ ds ∈ remaining tree, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  classical
  by_cases hg : WeightedBound B m
  · exact hg
  · have hold := source_branch_sound_next tree m hm he (by
      intro ds hds hp
      exfalso
      apply hg
      by_cases hit : extraCheck consumed ds = true
      · obtain ⟨b,hb,hbit⟩ := List.any_eq_true.mp hit
        have hslot : (fromCodes ds) (1,true) = some (decode b) :=
          of_decide_eq_true hbit
        have hq := hp (1,true) (decode b) hslot
        simp only [consumed, List.mem_cons, List.mem_nil_iff, or_false] at hb
        rcases hb with rfl | rfl
        · intro k d hk hd
          exact Nat.le_trans (BB6.Agent48E4B2Full.source_weighted m hm he hq k d hk hd) hB
        · intro k d hk hd
          exact Nat.le_trans (BB6.Agent48E4B4.source_weighted m hm he hq k d hk hd)
            (Nat.le_trans (by decide : 9940 ≤ 19721) (Nat.le_trans cap_ge_19721 hB))
      · apply hr ds _ hp
        exact List.mem_filter.mpr ⟨hds, by simp [hit]⟩)
    intro k d hk hd
    exact Nat.le_trans (hold k d hk hd)
      (Nat.le_trans (by decide : 15310 ≤ 19721) (Nat.le_trans cap_ge_19721 hB))

def residual := remaining BB6.Agent48Box11Lift.liftedE4

-- Census is an executable assertion, not a premise of the soundness theorem.
#eval do
  let n := residual.length
  let mass := (residual.map BB6.Agent48Box11Lift.mass).sum
  IO.println s!"E4 B2/B4 successor residual cylinders={n}, mass={mass}"
  if n != 62469 || mass != 47825925 then
    throw (IO.userError "E4 successor census differs from the frozen predecessor projection")

#print axioms source_weighted
end BB6.Agent48Box11E4CounterExtend

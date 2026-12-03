import Box11E4B8Extend
import Box11E4HostedCut
import E4B21Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4B21Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11E4Extend (extraCheck)

def remaining (tree : Tree) : List (Array Nat) :=
  (BB6.Agent48Box11E4B8Extend.remaining tree).filter
    fun ds => !(extraCheck [21] ds)

/-- Consume the complete B21 cylinder from the already accepted B2/B4/B24/B8
    successor. Retain the old exact residual tree and its weighted cap. -/
theorem source_weighted (B : Nat)
    (hB : BB6.Agent48Box11E4CounterExtend.cap ≤ B)
    (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hr : ∀ ds ∈ remaining tree, compatible (fromCodes ds) m →
      WeightedBound B m) : WeightedBound B m := by
  apply BB6.Agent48Box11E4B8Extend.source_weighted B hB tree m hm he
  intro ds hd hp
  by_cases hit : extraCheck [21] ds = true
  · obtain ⟨b,hb,hbit⟩ := List.any_eq_true.mp hit
    have hslot : (fromCodes ds) (1,true) = some (decode b) :=
      of_decide_eq_true hbit
    have hq := hp (1,true) (decode b) hslot
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    subst b
    intro k d hk hd
    exact Nat.le_trans (BB6.Agent48E4B21.source_weighted m hm he hq k d hk hd)
      (Nat.le_trans (by decide : 717 ≤ 19721)
        (Nat.le_trans BB6.Agent48Box11E4CounterExtend.cap_ge_19721 hB))
  · exact hr ds (List.mem_filter.mpr ⟨hd, by simp [hit]⟩) hp

def residual := remaining BB6.Agent48Box11Lift.liftedE4

-- Exact predicted census from the predecessor's per-B1 partition.
#eval do
  let n := residual.length
  let mass := (residual.map BB6.Agent48Box11Lift.mass).sum
  IO.println s!"E4 B2/B4/B24/B8/B21 successor residual cylinders={n}, mass={mass}"
  if n != 24534 || mass != 19054950 then
    throw (IO.userError "E4 B21 successor census differs from the frozen predecessor projection")

#print axioms source_weighted

/-- A stronger final assembly interface, independent of the enumerated
    residual list and of any native census: the only whole B1 branch
    hypotheses still required are 18 and 22. All other B1 cases are
    discharged by original-source weighted Covers. -/
theorem source_weighted_of_two (B : Nat)
    (hB : BB6.Agent48Box11E4CounterExtend.cap ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (h18 : m (1,true) = decode 18 → WeightedBound B m)
    (h22 : m (1,true) = decode 22 → WeightedBound B m) :
    WeightedBound B m := by
  have hsmall : 19721 ≤ B :=
    Nat.le_trans BB6.Agent48Box11E4CounterExtend.cap_ge_19721 hB
  by_cases hg : WeightedBound B m
  · exact hg
  · have hold := BB6.Agent48Box11E4HostedCut.cut m hm he (by
      intro b hb hq
      exfalso
      apply hg
      simp only [BB6.Agent48Box11E4Cut.remainingB1, List.mem_cons,
        List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B2Full.source_weighted m hm he hq k d hk hd) hB
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B4.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 9940 ≤ 19721) hsmall)
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B8.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 764 ≤ 19721) hsmall)
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B12.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 2762 ≤ 19721) hsmall)
      · exact h18 hq
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B19.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 15310 ≤ 19721) hsmall)
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B20.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 3346 ≤ 19721) hsmall)
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B21.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 717 ≤ 19721) hsmall)
      · exact h22 hq
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B23.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 2931 ≤ 19721) hsmall)
      · intro k d hk hd
        exact Nat.le_trans (BB6.Agent48E4B24Full.source_weighted m hm he hq k d hk hd)
          (Nat.le_trans (by decide : 5812 ≤ 19721) hsmall))
    intro k d hk hd
    exact Nat.le_trans (hold k d hk hd)
      (Nat.le_trans (by decide : 4261 ≤ 19721) hsmall)

#print axioms source_weighted_of_two

end BB6.Agent48Box11E4B21Extend

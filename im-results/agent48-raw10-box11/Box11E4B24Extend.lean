import Box11E4CounterExtend
import E4B24Full

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4B24Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11E4Extend (extraCheck)

def remaining (tree : Tree) : List (Array Nat) :=
  (BB6.Agent48Box11E4CounterExtend.remaining tree).filter
    fun ds => !(extraCheck [24] ds)

/-- Consume the complete B24 cylinder from the already accepted B2/B4
    successor. Retain the old exact residual tree and its weighted cap. -/
theorem source_weighted (B : Nat)
    (hB : BB6.Agent48Box11E4CounterExtend.cap ≤ B)
    (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hr : ∀ ds ∈ remaining tree, compatible (fromCodes ds) m →
      WeightedBound B m) : WeightedBound B m := by
  apply BB6.Agent48Box11E4CounterExtend.source_weighted B hB tree m hm he
  intro ds hd hp
  by_cases hit : extraCheck [24] ds = true
  · obtain ⟨b,hb,hbit⟩ := List.any_eq_true.mp hit
    have hslot : (fromCodes ds) (1,true) = some (decode b) :=
      of_decide_eq_true hbit
    have hq := hp (1,true) (decode b) hslot
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    subst b
    intro k d hk hd
    exact Nat.le_trans (BB6.Agent48E4B24Full.source_weighted m hm he hq k d hk hd)
      (Nat.le_trans (by decide : 5812 ≤ 19721)
        (Nat.le_trans BB6.Agent48Box11E4CounterExtend.cap_ge_19721 hB))
  · exact hr ds (List.mem_filter.mpr ⟨hd, by simp [hit]⟩) hp

def residual := remaining BB6.Agent48Box11Lift.liftedE4

-- Exact predicted census from the predecessor's per-B1 partition.
#eval do
  let n := residual.length
  let mass := (residual.map BB6.Agent48Box11Lift.mass).sum
  IO.println s!"E4 B2/B4/B24 successor residual cylinders={n}, mass={mass}"
  if n != 50655 || mass != 38261175 then
    throw (IO.userError "E4 B24 successor census differs from the frozen predecessor projection")

#print axioms source_weighted
end BB6.Agent48Box11E4B24Extend

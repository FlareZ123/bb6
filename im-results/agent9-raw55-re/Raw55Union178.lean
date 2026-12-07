import Raw55Union177
import Raw55LBData
import Raw55LB1BatchD
import Raw55XBatchF
import Raw55XBatchH

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent25Raw55Union178
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

abbrev lbParent := BB6.Agent9Raw55LBAudit.lbParent
open BB6.Agent9Raw55WholeSibling93 (extendsTable extendsTable_root extendsTable_sound expected)
open BB6.Agent25Raw55Progress (equalTable)

theorem lb_literal : equalTable lbParent (expected false false 1) = true := by decide

def selected (p : PartialMachine) : Bool :=
  extendsTable lbParent p ||
  BB6.Agent9Raw55LB1BatchD.selected p ||
  BB6.Agent9Raw55XBatchF.selected p ||
  BB6.Agent9Raw55XBatchH.selected p

def removed := BB6.Agent25Raw55Union177.remaining.filter (fun e => selected e.2)
def remaining := BB6.Agent25Raw55Union177.remaining.filter (fun e => !selected e.2)

theorem removed_count : removed.length = 22 := by decide
theorem remaining_count : remaining.length = 43 := by decide

theorem selected_sound_join (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 84192029983184729 m := by
  simp only [selected,Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have hr := extendsTable_root h BB6.Agent9Raw55LBAudit.lbParent_root
    have hb := quotientSafe hr (fun m hc => BB6.Agent9Raw55LBAudit.all_branch m (extendsTable_sound h m hc)) m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LB1BatchD.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55XBatchF.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55XBatchH.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 84192029983184729 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Union177.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hs : selected e.2 with
    | true => exact Or.inl (selected_sound_join e.2 hs m hq)
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hs]⟩,hq⟩

theorem residual_roots :
    remaining.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide

theorem cover_of_remaining {B : Nat} (hB : 84192029983184729 ≤ B)
    (h : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) BB6.Agent25Raw55Cut.parent := by
  refine Cover.leaf _ ?_
  intro m hm
  rcases refined_join m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp residual_roots e he)
    exact quotientSafe hf (h e he).sound m hq

#eval removed.length
#eval remaining.length
#print axioms lb_literal
#print axioms removed_count
#print axioms remaining_count
#print axioms selected_sound_join
#print axioms refined_join
#print axioms residual_roots
#print axioms cover_of_remaining
end BB6.Agent25Raw55Union178

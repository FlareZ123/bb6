import Raw43ParentCut
import Raw43RD1Data
import Raw43E0REData
import Raw43E1REData
import Raw43E0RFData
import Raw43E1LBData
import Raw43E0RCData
import Raw43E0LFData
import Raw43E1LAData
import Raw43E1LEData
import Raw43E1RFData
import Raw43E1LFData
import Raw43B1RCCompose
import Raw43B0RCCompose
import Raw43B0RACompose
import Raw43B1RACompose
import Raw43B1LBCompose
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43ParentExpandedFive
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent8TNFPath BB6.Agent25Raw43Parent
def remaining := BB6.Agent25Raw43Parent.before.filter fun e =>
  !(BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43RD.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43RD1.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RE.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1RE.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RF.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LB.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RC.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0LF.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LA.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LE.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1RF.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LF.p43child ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1RC.p ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B0RC.p ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B0RA.p ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1RA.p ||
    BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1LB.p)
theorem remaining_count : remaining.length = 5 := by decide
theorem root_entries : remaining.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide
theorem sound (m : Machine) (hm : TNFQuotientCompatible BB6.Agent25Raw43Parent.parent m) :
    WeightedBound 1713 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases canonicalSound 75 BB6.Agent25Raw43Parent.parent 4 BB6.Agent25Raw43Parent.tree (by decide) BB6.Agent25Raw43Parent.parent_support BB6.Agent25Raw43Parent.parent_root BB6.Agent25Raw43Parent.parent_nohalt BB6.Agent25Raw43Parent.checked m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · by_cases h0 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h0] at hq
      have hb := quotientSafe BB6.Agent25Raw43.p43child_root BB6.Agent25Raw43.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h1 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43RD.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h1] at hq
      have hb := quotientSafe BB6.Agent25Raw43RD.p43child_root BB6.Agent25Raw43RD.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h2 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43RD1.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h2] at hq
      have hb := quotientSafe BB6.Agent25Raw43RD1.p43child_root BB6.Agent25Raw43RD1.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h3 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RE.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h3] at hq
      have hb := quotientSafe BB6.Agent25Raw43E0RE.p43child_root BB6.Agent25Raw43E0RE.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h4 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1RE.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h4] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1RE.p43child_root BB6.Agent25Raw43E1RE.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h5 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RF.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h5] at hq
      have hb := quotientSafe BB6.Agent25Raw43E0RF.p43child_root BB6.Agent25Raw43E0RF.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h6 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LB.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h6] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1LB.p43child_root BB6.Agent25Raw43E1LB.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h7 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0RC.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h7] at hq
      have hb := quotientSafe BB6.Agent25Raw43E0RC.p43child_root BB6.Agent25Raw43E0RC.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h8 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E0LF.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h8] at hq
      have hb := quotientSafe BB6.Agent25Raw43E0LF.p43child_root BB6.Agent25Raw43E0LF.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h9 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LA.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h9] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1LA.p43child_root BB6.Agent25Raw43E1LA.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h10 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LE.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h10] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1LE.p43child_root BB6.Agent25Raw43E1LE.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h11 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1RF.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h11] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1RF.p43child_root BB6.Agent25Raw43E1RF.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h12 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43E1LF.p43child = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h12] at hq
      have hb := quotientSafe BB6.Agent25Raw43E1LF.p43child_root BB6.Agent25Raw43E1LF.all43child m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h13 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1RC.p = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h13] at hq
      have hb := BB6.Agent25Raw43B1RC.all_quotient m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h14 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B0RC.p = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h14] at hq
      have hb := BB6.Agent25Raw43B0RC.all_quotient m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h15 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B0RA.p = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h15] at hq
      have hb := BB6.Agent25Raw43B0RA.all_quotient m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h16 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1RA.p = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h16] at hq
      have hb := BB6.Agent25Raw43B1RA.all_quotient m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    by_cases h17 : BB6.Agent25Raw43Parent.equalTable e.2 BB6.Agent25Raw43B1LB.p = true
    · rw [BB6.Agent25Raw43Parent.equalTable_sound h17] at hq
      have hb := BB6.Agent25Raw43B1LB.all_quotient m hq
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    exact Or.inr ⟨e, by simp [remaining,BB6.Agent25Raw43Parent.before,he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17], hq⟩
theorem cover {B : Nat} (hB : 1713 ≤ B)
    (hRest : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) BB6.Agent25Raw43Parent.parent := by
  apply Cover.leaf
  intro m hm
  rcases sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e he)
    exact quotientSafe hf (hRest e he).sound m hq
#print axioms remaining_count
#print axioms sound
#print axioms cover
end BB6.Agent25Raw43ParentExpandedFive

import Raw55Progress
import Raw55RAData
import Raw55RBData
import Raw55REData
import Raw55RFData
import Raw55LCData
import Raw55RD1Data
import Raw55LAData
import Raw55RB1Data
import Raw55RCData

set_option maxRecDepth 550000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55WholeSibling93
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

/-- Every defined transition of p is retained, unchanged, by q. -/
def extendsTable (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun i =>
    [false,true].all fun b =>
      decide (p (i,b) = none ∨ q (i,b) = p (i,b))

theorem extendsTable_at {p q : PartialMachine}
    (h : extendsTable p q = true) (s : Slot) :
    p s = none ∨ q s = p s := by
  unfold extendsTable at h
  have hi := List.all_eq_true.mp h s.1 (List.mem_finRange s.1)
  have hb : s.2 ∈ [false,true] := by cases s.2 <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hi s.2 hb)

theorem extendsTable_sound {p q : PartialMachine}
    (h : extendsTable p q = true) (m : Machine) :
    compatible q m → compatible p m := by
  intro hm s t hp
  rcases extendsTable_at h s with hnone | heq
  · rw [hp] at hnone
    contradiction
  · apply hm s t
    rw [heq]
    exact hp

theorem extendsTable_root {p q : PartialMachine}
    (h : extendsTable p q = true)
    (hp : p initialSlot = some (some ⟨true,true,1⟩)) :
    q initialSlot = some (some ⟨true,true,1⟩) := by
  rcases extendsTable_at h initialSlot with hnone | heq
  · rw [hp] at hnone
    contradiction
  · rw [heq, hp]


/-- The receiving literal specifies the five fixed Raw55 slots and E1. -/
def expected (w r : Bool) (q : Fin 6) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨w,r,q⟩)
  | _,_ => none

abbrev p0 := BB6.Agent9Raw55RAAudit.raParent
theorem literal0 : equalTable p0 (expected false true 0) = true := by decide
theorem bound0 (m : Machine) (hm : compatible p0 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RAAudit.all_branch m hm k d hk hd) (by decide)

theorem cover0 (p : PartialMachine) (h : extendsTable p0 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RAAudit.raParent_root
  exact quotientSafe hr (fun m hc => bound0 m (extendsTable_sound h m hc)) m hm

theorem count0 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p0 e.2)).length = 12 := by decide

abbrev p1 := BB6.Agent9Raw55RBAudit.rbParent
theorem literal1 : equalTable p1 (expected false true 1) = true := by decide
theorem bound1 (m : Machine) (hm : compatible p1 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RBAudit.all_branch m hm k d hk hd) (by decide)

theorem cover1 (p : PartialMachine) (h : extendsTable p1 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RBAudit.rbParent_root
  exact quotientSafe hr (fun m hc => bound1 m (extendsTable_sound h m hc)) m hm

theorem count1 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p1 e.2)).length = 12 := by decide

abbrev p2 := BB6.Agent9Raw55REAudit.reParent
theorem literal2 : equalTable p2 (expected false true 4) = true := by decide
theorem bound2 (m : Machine) (hm : compatible p2 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55REAudit.all_re m hm k d hk hd) (by decide)

theorem cover2 (p : PartialMachine) (h : extendsTable p2 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55REAudit.reParent_root
  exact quotientSafe hr (fun m hc => bound2 m (extendsTable_sound h m hc)) m hm

theorem count2 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p2 e.2)).length = 6 := by decide

abbrev p3 := BB6.Agent9Raw55RFAudit.rfParent
theorem literal3 : equalTable p3 (expected false true 5) = true := by decide
theorem bound3 (m : Machine) (hm : compatible p3 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RFAudit.all_branch m hm k d hk hd) (by decide)

theorem cover3 (p : PartialMachine) (h : extendsTable p3 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RFAudit.rfParent_root
  exact quotientSafe hr (fun m hc => bound3 m (extendsTable_sound h m hc)) m hm

theorem count3 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p3 e.2)).length = 14 := by decide

abbrev p4 := BB6.Agent9Raw55LCAudit.lcParent
theorem literal4 : equalTable p4 (expected true false 2) = true := by decide
theorem bound4 (m : Machine) (hm : compatible p4 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55LCAudit.all_branch m hm k d hk hd) (by decide)

theorem cover4 (p : PartialMachine) (h : extendsTable p4 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55LCAudit.lcParent_root
  exact quotientSafe hr (fun m hc => bound4 m (extendsTable_sound h m hc)) m hm

theorem count4 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p4 e.2)).length = 6 := by decide

abbrev p5 := BB6.Agent9Raw55RD1Audit.rd1Parent
theorem literal5 : equalTable p5 (expected true true 3) = true := by decide
theorem bound5 (m : Machine) (hm : compatible p5 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RD1Audit.all_branch m hm k d hk hd) (by decide)

theorem cover5 (p : PartialMachine) (h : extendsTable p5 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RD1Audit.rd1Parent_root
  exact quotientSafe hr (fun m hc => bound5 m (extendsTable_sound h m hc)) m hm

theorem count5 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p5 e.2)).length = 6 := by decide

abbrev p6 := BB6.Agent9Raw55LAAudit.laParent
theorem literal6 : equalTable p6 (expected false false 0) = true := by decide
theorem bound6 (m : Machine) (hm : compatible p6 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55LAAudit.all_branch m hm k d hk hd) (by decide)

theorem cover6 (p : PartialMachine) (h : extendsTable p6 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55LAAudit.laParent_root
  exact quotientSafe hr (fun m hc => bound6 m (extendsTable_sound h m hc)) m hm

theorem count6 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p6 e.2)).length = 13 := by decide

abbrev p7 := BB6.Agent9Raw55RB1Audit.rb1Parent
theorem literal7 : equalTable p7 (expected true true 1) = true := by decide
theorem bound7 (m : Machine) (hm : compatible p7 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RB1Audit.all_branch m hm k d hk hd) (by decide)

theorem cover7 (p : PartialMachine) (h : extendsTable p7 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RB1Audit.rb1Parent_root
  exact quotientSafe hr (fun m hc => bound7 m (extendsTable_sound h m hc)) m hm

theorem count7 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p7 e.2)).length = 13 := by decide

abbrev p8 := BB6.Agent9Raw55RCAudit.rcParent
theorem literal8 : equalTable p8 (expected true true 2) = true := by decide
theorem bound8 (m : Machine) (hm : compatible p8 m) : WeightedBound 100006 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent9Raw55RCAudit.all_branch m hm k d hk hd) (by decide)

theorem cover8 (p : PartialMachine) (h : extendsTable p8 p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  have hr := extendsTable_root h BB6.Agent9Raw55RCAudit.rcParent_root
  exact quotientSafe hr (fun m hc => bound8 m (extendsTable_sound h m hc)) m hm

theorem count8 : (BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p8 e.2)).length = 11 := by decide

def selected (p : PartialMachine) : Bool :=
  extendsTable p0 p ||
  extendsTable p1 p ||
  extendsTable p2 p ||
  extendsTable p3 p ||
  extendsTable p4 p ||
  extendsTable p5 p ||
  extendsTable p6 p ||
  extendsTable p7 p ||
  extendsTable p8 p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact cover0 p h m hm
  · exact cover1 p h m hm
  · exact cover2 p h m hm
  · exact cover3 p h m hm
  · exact cover4 p h m hm
  · exact cover5 p h m hm
  · exact cover6 p h m hm
  · exact cover7 p h m hm
  · exact cover8 p h m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 93 := by decide
theorem remaining_count : remaining.length = 178 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms literal0
#print axioms count0
#print axioms literal1
#print axioms count1
#print axioms literal2
#print axioms count2
#print axioms literal3
#print axioms count3
#print axioms literal4
#print axioms count4
#print axioms literal5
#print axioms count5
#print axioms literal6
#print axioms count6
#print axioms literal7
#print axioms count7
#print axioms literal8
#print axioms count8
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55WholeSibling93

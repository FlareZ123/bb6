import Raw40E1EighteenCount
import Raw40A0REE10LAExact
import Raw40A0REE10LBExact
import Raw40A0REE10LEExact
import Raw40A0REE10RBExact
import Raw40A0REE10RCExact
import Raw40A0REE10RDExact
import Raw40A0REE10REExact
import Raw40A0REE10RFExact
import Raw40A0REE11LAExact
import Raw40A0REE11LBExact
import Raw40A0REE11LCExact
import Raw40A0REE11LEExact
import Raw40A0REE11LFExact
import Raw40A0REE11RBExact
import Raw40A0REE11RCExact
import Raw40A0REE11RDExact
import Raw40A0REE11REExact
import Raw40A0REE11RFExact

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1Eighteen
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount

/-- Bind the exact original-source children to the structural frontier roster. -/
theorem closed_eq : closed = [BB6.Agent19Raw40.Raw40A0REE10LA.p, BB6.Agent19Raw40.Raw40A0REE10LB.p, BB6.Agent19Raw40.Raw40A0REE10LE.p, BB6.Agent19Raw40.Raw40A0REE10RB.p, BB6.Agent19Raw40.Raw40A0REE10RC.p, BB6.Agent19Raw40.Raw40A0REE10RD.p, BB6.Agent19Raw40.Raw40A0REE10RE.p, BB6.Agent19Raw40.Raw40A0REE10RF.p, BB6.Agent19Raw40.Raw40A0REE11LA.p, BB6.Agent19Raw40.Raw40A0REE11LB.p, BB6.Agent19Raw40.Raw40A0REE11LC.p, BB6.Agent19Raw40.Raw40A0REE11LE.p, BB6.Agent19Raw40.Raw40A0REE11LF.p, BB6.Agent19Raw40.Raw40A0REE11RB.p, BB6.Agent19Raw40.Raw40A0REE11RC.p, BB6.Agent19Raw40.Raw40A0REE11RD.p, BB6.Agent19Raw40.Raw40A0REE11RE.p, BB6.Agent19Raw40.Raw40A0REE11RF.p] := by
  have h0 : child ⟨false,false,0⟩ = BB6.Agent19Raw40.Raw40A0REE10LA.p :=
    equalTable_sound _ _ (by decide)
  have h1 : child ⟨false,false,1⟩ = BB6.Agent19Raw40.Raw40A0REE10LB.p :=
    equalTable_sound _ _ (by decide)
  have h2 : child ⟨false,false,4⟩ = BB6.Agent19Raw40.Raw40A0REE10LE.p :=
    equalTable_sound _ _ (by decide)
  have h3 : child ⟨false,true,1⟩ = BB6.Agent19Raw40.Raw40A0REE10RB.p :=
    equalTable_sound _ _ (by decide)
  have h4 : child ⟨false,true,2⟩ = BB6.Agent19Raw40.Raw40A0REE10RC.p :=
    equalTable_sound _ _ (by decide)
  have h5 : child ⟨false,true,3⟩ = BB6.Agent19Raw40.Raw40A0REE10RD.p :=
    equalTable_sound _ _ (by decide)
  have h6 : child ⟨false,true,4⟩ = BB6.Agent19Raw40.Raw40A0REE10RE.p :=
    equalTable_sound _ _ (by decide)
  have h7 : child ⟨false,true,5⟩ = BB6.Agent19Raw40.Raw40A0REE10RF.p :=
    equalTable_sound _ _ (by decide)
  have h8 : child ⟨true,false,0⟩ = BB6.Agent19Raw40.Raw40A0REE11LA.p :=
    equalTable_sound _ _ (by decide)
  have h9 : child ⟨true,false,1⟩ = BB6.Agent19Raw40.Raw40A0REE11LB.p :=
    equalTable_sound _ _ (by decide)
  have h10 : child ⟨true,false,2⟩ = BB6.Agent19Raw40.Raw40A0REE11LC.p :=
    equalTable_sound _ _ (by decide)
  have h11 : child ⟨true,false,4⟩ = BB6.Agent19Raw40.Raw40A0REE11LE.p :=
    equalTable_sound _ _ (by decide)
  have h12 : child ⟨true,false,5⟩ = BB6.Agent19Raw40.Raw40A0REE11LF.p :=
    equalTable_sound _ _ (by decide)
  have h13 : child ⟨true,true,1⟩ = BB6.Agent19Raw40.Raw40A0REE11RB.p :=
    equalTable_sound _ _ (by decide)
  have h14 : child ⟨true,true,2⟩ = BB6.Agent19Raw40.Raw40A0REE11RC.p :=
    equalTable_sound _ _ (by decide)
  have h15 : child ⟨true,true,3⟩ = BB6.Agent19Raw40.Raw40A0REE11RD.p :=
    equalTable_sound _ _ (by decide)
  have h16 : child ⟨true,true,4⟩ = BB6.Agent19Raw40.Raw40A0REE11RE.p :=
    equalTable_sound _ _ (by decide)
  have h17 : child ⟨true,true,5⟩ = BB6.Agent19Raw40.Raw40A0REE11RF.p :=
    equalTable_sound _ _ (by decide)
  simp only [closed, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem all_quotient : ∀ p ∈ closed, ∀ m, TNFQuotientCompatible p m → WeightedBound 9373 m := by
  intro p hp m hm
  rw [closed_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10LA.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10LB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10LE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10RB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10RC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10RD.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10RF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11LA.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11LB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11LC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11LE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11LF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11RB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11RC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11RD.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE11RF.all_quotient m hm n d hn hd) (by decide)

theorem prune_sound (B : Nat) (hB : 9373 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ prune frontier, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hh : closed.any (equalTable e.2) = true
    · obtain ⟨p,hp,heq⟩ := List.any_eq_true.mp hh
      have eq := equalTable_sound e.2 p heq
      left
      intro n d hn hd
      exact Nat.le_trans (all_quotient p hp m (eq ▸ hq) n d hn hd) hB
    · exact Or.inr ⟨e,by simp [prune,he,hh],hq⟩

/-- An unconditional refinement of the original local canonical cut,
    once all eighteen imported source closures compile. -/
theorem local_refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 9373 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  apply prune_sound 9373 (by decide) BB6.Agent19Raw40.canonicalRemaining m
  rcases BB6.Agent19Raw40.canonical_local_sound m hm with h | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (h n d hn hd) (by decide))
  · exact Or.inr h

#print axioms closed_eq
#print axioms all_quotient
#print axioms prune_sound
#print axioms local_refined
end BB6.Agent42Raw40E1Eighteen

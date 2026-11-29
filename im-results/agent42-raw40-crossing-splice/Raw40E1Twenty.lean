import Raw40E1TwentyCount
import Raw40A0REE10LFAll
import Raw40A1REE10LAAll
import Raw40A1REE10LBAll
import Raw40A1REE10LCAll
import Raw40A1REE10LDAll
import Raw40A1REE10LFAll
import Raw40A1REE10RBAll
import Raw40A1REE10RCAll
import Raw40A1REE10RDAll
import Raw40A1REE10REAll
import Raw40A1REE10RFAll
import Raw40A1REE11LBAll
import Raw40A1REE11LCAll
import Raw40A1REE11LDAll
import Raw40A1REE11LEAll
import Raw40A1REE11LFAll
import Raw40A1REE11RBAll
import Raw40A1REE11RCAll
import Raw40A1REE11REAll
import Raw40A1REE11RFAll

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1Twenty
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount BB6.Agent42Raw40E1TwentyCount

theorem extra_eq : extra = [BB6.Agent19Raw40.Raw40A0REE10LF.p, BB6.Agent19Raw40.Raw40A1REE10LA.p, BB6.Agent19Raw40.Raw40A1REE10LB.p, BB6.Agent19Raw40.Raw40A1REE10LC.p, BB6.Agent19Raw40.Raw40A1REE10LD.p, BB6.Agent19Raw40.Raw40A1REE10LF.p, BB6.Agent19Raw40.Raw40A1REE10RB.p, BB6.Agent19Raw40.Raw40A1REE10RC.p, BB6.Agent19Raw40.Raw40A1REE10RD.p, BB6.Agent19Raw40.Raw40A1REE10RE.p, BB6.Agent19Raw40.Raw40A1REE10RF.p, BB6.Agent19Raw40.Raw40A1REE11LB.p, BB6.Agent19Raw40.Raw40A1REE11LC.p, BB6.Agent19Raw40.Raw40A1REE11LD.p, BB6.Agent19Raw40.Raw40A1REE11LE.p, BB6.Agent19Raw40.Raw40A1REE11LF.p, BB6.Agent19Raw40.Raw40A1REE11RB.p, BB6.Agent19Raw40.Raw40A1REE11RC.p, BB6.Agent19Raw40.Raw40A1REE11RE.p, BB6.Agent19Raw40.Raw40A1REE11RF.p] := by
  have h0 : child ⟨false,false,5⟩ = BB6.Agent19Raw40.Raw40A0REE10LF.p :=
    equalTable_sound _ _ (by decide)
  have h1 : child1 ⟨false,false,0⟩ = BB6.Agent19Raw40.Raw40A1REE10LA.p :=
    equalTable_sound _ _ (by decide)
  have h2 : child1 ⟨false,false,1⟩ = BB6.Agent19Raw40.Raw40A1REE10LB.p :=
    equalTable_sound _ _ (by decide)
  have h3 : child1 ⟨false,false,2⟩ = BB6.Agent19Raw40.Raw40A1REE10LC.p :=
    equalTable_sound _ _ (by decide)
  have h4 : child1 ⟨false,false,3⟩ = BB6.Agent19Raw40.Raw40A1REE10LD.p :=
    equalTable_sound _ _ (by decide)
  have h5 : child1 ⟨false,false,5⟩ = BB6.Agent19Raw40.Raw40A1REE10LF.p :=
    equalTable_sound _ _ (by decide)
  have h6 : child1 ⟨false,true,1⟩ = BB6.Agent19Raw40.Raw40A1REE10RB.p :=
    equalTable_sound _ _ (by decide)
  have h7 : child1 ⟨false,true,2⟩ = BB6.Agent19Raw40.Raw40A1REE10RC.p :=
    equalTable_sound _ _ (by decide)
  have h8 : child1 ⟨false,true,3⟩ = BB6.Agent19Raw40.Raw40A1REE10RD.p :=
    equalTable_sound _ _ (by decide)
  have h9 : child1 ⟨false,true,4⟩ = BB6.Agent19Raw40.Raw40A1REE10RE.p :=
    equalTable_sound _ _ (by decide)
  have h10 : child1 ⟨false,true,5⟩ = BB6.Agent19Raw40.Raw40A1REE10RF.p :=
    equalTable_sound _ _ (by decide)
  have h11 : child1 ⟨true,false,1⟩ = BB6.Agent19Raw40.Raw40A1REE11LB.p :=
    equalTable_sound _ _ (by decide)
  have h12 : child1 ⟨true,false,2⟩ = BB6.Agent19Raw40.Raw40A1REE11LC.p :=
    equalTable_sound _ _ (by decide)
  have h13 : child1 ⟨true,false,3⟩ = BB6.Agent19Raw40.Raw40A1REE11LD.p :=
    equalTable_sound _ _ (by decide)
  have h14 : child1 ⟨true,false,4⟩ = BB6.Agent19Raw40.Raw40A1REE11LE.p :=
    equalTable_sound _ _ (by decide)
  have h15 : child1 ⟨true,false,5⟩ = BB6.Agent19Raw40.Raw40A1REE11LF.p :=
    equalTable_sound _ _ (by decide)
  have h16 : child1 ⟨true,true,1⟩ = BB6.Agent19Raw40.Raw40A1REE11RB.p :=
    equalTable_sound _ _ (by decide)
  have h17 : child1 ⟨true,true,2⟩ = BB6.Agent19Raw40.Raw40A1REE11RC.p :=
    equalTable_sound _ _ (by decide)
  have h18 : child1 ⟨true,true,4⟩ = BB6.Agent19Raw40.Raw40A1REE11RE.p :=
    equalTable_sound _ _ (by decide)
  have h19 : child1 ⟨true,true,5⟩ = BB6.Agent19Raw40.Raw40A1REE11RF.p :=
    equalTable_sound _ _ (by decide)
  simp only [extra, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem all_quotient : ∀ p ∈ extra, ∀ m, TNFQuotientCompatible p m → WeightedBound 41678 m := by
  intro p hp m hm
  rw [extra_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A0REE10LF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LA.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LD.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RD.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11LB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11LC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11LD.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11LE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11LF.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11RB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11RC.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE11RF.all_quotient m hm n d hn hd) (by decide)

theorem prune_sound (B : Nat) (hB : 41678 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ pruneExtra frontier, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hh : extra.any (equalTable e.2) = true
    · obtain ⟨p,hp,heq⟩ := List.any_eq_true.mp hh
      have eq := equalTable_sound e.2 p heq
      left
      intro n d hn hd
      exact Nat.le_trans (all_quotient p hp m (eq ▸ hq) n d hn hd) hB
    · exact Or.inr ⟨e,by simp [pruneExtra,he,hh],hq⟩

theorem local_refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 41678 m ∨ ∃ e ∈ remainingExtra, TNFQuotientCompatible e.2 m := by
  apply prune_sound 41678 (by decide) BB6.Agent19Raw40.canonicalRemaining m
  rcases BB6.Agent19Raw40.canonical_local_sound m hm with h | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (h n d hn hd) (by decide))
  · exact Or.inr h

#print axioms extra_eq
#print axioms all_quotient
#print axioms prune_sound
#print axioms local_refined
end BB6.Agent42Raw40E1Twenty

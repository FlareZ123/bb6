import Raw54OneRDGraft

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.KeyJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDGraft

def extendsCheck (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun s => [false,true].all fun a =>
    decide (q (s,a) = none ∨ p (s,a) = q (s,a))

theorem extends_sound {p q : PartialMachine} (h : extendsCheck p q = true)
    (m : Machine) (hm : compatible p m) : compatible q m := by
  intro s t ht
  rcases s with ⟨i,a⟩
  have ha := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) a (by cases a <;> simp)
  rcases of_decide_eq_true ha with h0 | he
  · rw [ht] at h0; contradiction
  · exact hm (i,a) t (he.trans ht)

theorem restrictCover {p q : PartialMachine} {a b : Nat} (hab : a ≤ b)
    (h : extendsCheck p q = true) (c : Cover (WeightedBound a) q) : Cover (WeightedBound b) p :=
  Cover.leaf p (fun m hm k d hk hd => Nat.le_trans (c.sound m (extends_sound h m hm) k d hk hd) hab)

def included (xs ys : List (List (Option Transition))) : Bool :=
  xs.all (fun k => decide (k ∈ ys))

theorem included_sound {xs ys : List (List (Option Transition))} (h : included xs ys = true) :
    ∀ k ∈ xs, k ∈ ys := by
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

theorem checkedSubset {B : Nat} {xs ys : List (List (Option Transition))}
    (h : included xs ys = true) (c : CoveredKeys B ys) : CoveredKeys B xs :=
  subsetCovered (included_sound h) c

#print axioms extends_sound
#print axioms restrictCover
#print axioms checkedSubset
end BB6.Agent8Raw54.KeyJoin

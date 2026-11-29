import Agent46CanonicalCut
import Raw30ZeroLDRoot
import Raw30OneLCRoot
import Raw30OneLDRoot
import Raw30OneRDRoot
import Raw30ZeroRERoot
import Raw30OneRERoot
import Raw30ZeroLARoot

namespace BB6.Agent32Raw30FrontierPrune
open BB6Coverage BB6.Agent13BlankDelay

/-- q is an extension of p, checked literally over all twelve slots.
    Unlike table equality this allows a six-hole Cover to discharge every
    compatible descendant in a previously checked five-hole frontier. -/
def extends (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun s => [false,true].all fun a =>
    match p (s,a) with
    | none => true
    | some t => decide (q (s,a) = some t)

theorem extends_sound {p q : PartialMachine} (h : extends p q = true)
    (m : Machine) (hm : compatible q m) : compatible p m := by
  intro slot t ht
  rcases slot with ⟨s,a⟩
  unfold extends at h
  have hs := List.all_eq_true.mp h s (List.mem_finRange s)
  have ha := List.all_eq_true.mp hs a (by cases a <;> simp)
  rw [ht] at ha
  exact hm (s,a) t (of_decide_eq_true ha)

abbrev Entry := List Move × PartialMachine
def prune (F : List Entry) (closed : List PartialMachine) : List Entry :=
  F.filter fun e => !(closed.any fun p => extends p e.2)

/-- Reuse an arbitrary earlier checked residual theorem. No repeated
    first-hole or decider checking; only exact ancestor inclusion. -/
theorem prune_sound (F : List Entry) (closed : List PartialMachine) (B : Nat)
    (hc : ∀ p ∈ closed, ∀ m, compatible p m → WeightedBound B m)
    (hr : ∀ e ∈ prune F closed, ∀ m, compatible e.2 m → WeightedBound B m) :
    ∀ e ∈ F, ∀ m, compatible e.2 m → WeightedBound B m := by
  intro e he m hm
  cases hh : closed.any (fun p => extends p e.2) with
  | false =>
    apply hr e _ m hm
    exact List.mem_filter.mpr ⟨he,by simp [hh]⟩
  | true =>
    obtain ⟨p,hp,hpq⟩ := List.any_eq_true.mp hh
    exact hc p hp m (extends_sound hpq m hm)

def accepted : List PartialMachine := [
  BB6.Agent32Raw30ZeroLD.parent,
  BB6.Agent32Raw30OneLC.parent,
  BB6.Agent32Raw30OneLD.parent,
  BB6.Agent32Raw30OneRD.parent,
  BB6.Agent32Raw30ZeroRE.parent,
  BB6.Agent32Raw30OneRE.parent,
  BB6.Agent32Raw30ZeroLA.parent]

theorem accepted_cover (B : Nat) (hB : 2000 ≤ B) :
    ∀ p ∈ accepted, ∀ m, compatible p m → WeightedBound B m := by
  intro p hp m hm k d hk hd
  simp only [accepted,List.mem_cons,List.mem_nil_iff,false_or] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.le_trans (BB6.Agent32Raw30ZeroLD.cover m hm k d hk hd) (by omega)
  · exact Nat.le_trans (BB6.Agent32Raw30OneLC.cover m hm k d hk hd) (by omega)
  · exact Nat.le_trans (BB6.Agent32Raw30OneLD.cover m hm k d hk hd) (by omega)
  · exact Nat.le_trans (BB6.Agent32Raw30OneRD.cover m hm k d hk hd) (by omega)
  · exact Nat.le_trans (BB6.Agent32Raw30ZeroRE.cover m hm k d hk hd) hB
  · exact Nat.le_trans (BB6.Agent32Raw30OneRE.cover m hm k d hk hd) hB
  · exact Nat.le_trans (BB6.Agent32Raw30ZeroLA.cover m hm k d hk hd) hB

/-- The old frontier can be supplied by any of the previously generated
    Raw30 refinement modules. It need not be recompiled with a new Cut. -/
theorem refine_accepted (p : PartialMachine) (F : List Entry) (B : Nat)
    (hB : 2000 ≤ B)
    (old : (∀ e ∈ F, ∀ m, compatible e.2 m → WeightedBound B m) →
      ∀ m, compatible p m → WeightedBound B m)
    (rest : ∀ e ∈ prune F accepted, ∀ m, compatible e.2 m → WeightedBound B m) :
    ∀ m, compatible p m → WeightedBound B m :=
  old (prune_sound F accepted B (accepted_cover B hB) rest)

#print axioms extends_sound
#print axioms refine_accepted
end BB6.Agent32Raw30FrontierPrune

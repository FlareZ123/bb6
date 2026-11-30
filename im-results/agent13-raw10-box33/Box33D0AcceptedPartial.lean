import Box33D0Cut
import Box33D12V14Closure
import Box33D12V16Closure
import Box33D14V6Closure
import Box33D14V12Closure
import Box33D14V17Closure
import Box33D17V12Closure
import Box33D17V16Closure
import Box33D17V18Closure
import Box33D17V21Closure
import Box33D17V22Closure
import Box33D17V23Closure
import Box33D18V2Closure
import Box33D18V14Closure
import Box33D18V16Closure
import Box33D18V18Closure
import Box33D18V22Closure

namespace BB6.Agent13.Box33D0AcceptedPartial

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49Box
open BB6.Agent49BoxBridge (raw10Remainder)
open BB6.Agent13.Box33D0

theorem weaken {a b : Nat} {m : Machine} (hle : a ≤ b)
    (h : WeightedBound a m) : WeightedBound b m := by
  intro k l hk hl
  exact Nat.le_trans (h k l hk hl) hle

/-- Sixteen residual six-hole cylinders with pinned source-proof inputs;
    the parent CI job compiles and audits these dependencies together. -/
def acceptedChild (d v : Fin 25) : Prop :=
  (d.val = 12 ∧ v.val = 14) ∨
  (d.val = 12 ∧ v.val = 16) ∨
  (d.val = 14 ∧ v.val = 6) ∨
  (d.val = 14 ∧ v.val = 12) ∨
  (d.val = 14 ∧ v.val = 17) ∨
  (d.val = 17 ∧ v.val = 12) ∨
  (d.val = 17 ∧ v.val = 16) ∨
  (d.val = 17 ∧ v.val = 18) ∨
  (d.val = 17 ∧ v.val = 21) ∨
  (d.val = 17 ∧ v.val = 22) ∨
  (d.val = 17 ∧ v.val = 23) ∨
  (d.val = 18 ∧ v.val = 2) ∨
  (d.val = 18 ∧ v.val = 14) ∨
  (d.val = 18 ∧ v.val = 16) ∨
  (d.val = 18 ∧ v.val = 18) ∨
  (d.val = 18 ∧ v.val = 22)

/-- The original 161-child residual list with the fifteen staged cylinders removed. -/
def remainingAccepted (d : Fin 25) : List (Fin 25) :=
  (remaining d).filter (fun v => !(decide (acceptedChild d v)))

theorem remaining_count_accepted :
    (retained.map fun d => (remainingAccepted d).length).sum = 145 := by
  decide

theorem accepted_bound (d v : Fin 25) (h : acceptedChild d v)
    (m : Machine) (hm : compatible (child d v) m) :
    WeightedBound 1000000 m := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (12 : Fin 25) := Fin.ext hd
    have hv' : v = (14 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact weaken (by omega : 176 ≤ 1000000) (BB6.Agent13.Box33D12V14.sourceBound m hm)
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (12 : Fin 25) := Fin.ext hd
    have hv' : v = (16 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact weaken (by omega : 200 ≤ 1000000) (BB6.Agent13.Box33D12V16.sourceBound m hm)
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (14 : Fin 25) := Fin.ext hd
    have hv' : v = (6 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact weaken (by omega : 648 ≤ 1000000) (BB6.Agent13.Box33D14V6.sourceBound m hm)
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (14 : Fin 25) := Fin.ext hd
    have hv' : v = (12 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D14V12.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (14 : Fin 25) := Fin.ext hd
    have hv' : v = (17 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact weaken (by omega : 790 ≤ 1000000) (BB6.Agent13.Box33D14V17.sourceBound m hm)
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (12 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V12.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (16 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V16.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (18 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V18.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (21 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V21.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (22 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V22.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (17 : Fin 25) := Fin.ext hd
    have hv' : v = (23 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D17V23.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (18 : Fin 25) := Fin.ext hd
    have hv' : v = (2 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D18V2.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (18 : Fin 25) := Fin.ext hd
    have hv' : v = (14 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D18V14.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (18 : Fin 25) := Fin.ext hd
    have hv' : v = (16 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D18V16.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (18 : Fin 25) := Fin.ext hd
    have hv' : v = (18 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D18V18.sourceBound m hm
  · rcases h with ⟨hd, hv⟩
    have hd' : d = (18 : Fin 25) := Fin.ext hd
    have hv' : v = (22 : Fin 25) := Fin.ext hv
    subst d
    subst v
    exact BB6.Agent13.Box33D18V22.sourceBound m hm

/-- Raw10 rectangle-33 is now conditional on 145, rather than 161
    six-hole child Covers; the sixteen staged child certificates are discharged here. -/
theorem source_upper_accepted
    (hOpen : ∀ d ∈ retained, ∀ v ∈ remainingAccepted d, ∀ m,
      compatible (child d v) m → WeightedBound 1000000 m) :
    ∀ m, Fits raw10Remainder[33]! m → WeightedBound 1000000 m := by
  apply source_upper 1000000 (by omega)
  intro d hd v hv m hm
  by_cases ha : acceptedChild d v
  · exact accepted_bound d v ha m hm
  · exact hOpen d hd v (by simp [remainingAccepted, hv, ha]) m hm

#print axioms remaining_count_accepted
#print axioms accepted_bound
#print axioms source_upper_accepted

end BB6.Agent13.Box33D0AcceptedPartial

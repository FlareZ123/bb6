/- Historical proof: the two tables in this module are not the literal Raw132 LD residuals 10147 and 14341. They have C1=0LA rather than 0RA (and 10147 also has E1=1RE rather than 1LE). For literal residual covers use Raw132LDExactPair.lean. The original statements below remain about their explicitly encoded machines. -/
import Agent46CanonicalCut
import FARCheck
import SweepPumping

open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6Coverage.FAR

namespace BB6.Agent20Raw132LDLEPair

/-- E1=1LE residual 10147. The row-major FAR code table has its sole
    unassigned slot at B1 (code 24). -/
def table10147 : PartialMachine :=
  FAR.fromCodes [7,0,11,24,13,0,17,20,14,19,5,0]

/-- Safety invariant: whenever the control is A or F, the immediate right
    neighbor is blank; whenever it is B, the scanned cell is blank. -/
def safe10147 (z : Z0) : Prop :=
  (z.q.val = 0 → z.r.headD false = false) ∧
  (z.q.val = 5 → z.r.headD false = false) ∧
  (z.q.val = 1 → z.l.headD false = false)

theorem start_safe10147 : safe10147 ⟨0,[],[]⟩ := by
  simp [safe10147]

/-- The exact 12-slot table preserves the invariant and never queries B1. -/
theorem step_safe10147 (z : Z0) (hz : safe10147 z) :
    ∃ z', step0 table10147 z = some z' ∧ safe10147 z' := by
  rcases z with ⟨q,l,r⟩
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 := by omega
  rcases hq with hq|hq|hq|hq|hq|hq
  · have hq' : q = (0 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (1 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (2 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (3 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (4 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (5 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe10147, step0, table10147, FAR.fromCodes, move0] <;> omega

theorem run0_safe10147 (n : Nat) (z : Z0) (hs : safe10147 z) :
    ∃ z', run0 table10147 n z = some z' ∧ safe10147 z' := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hs⟩
  | succ n ih =>
    obtain ⟨z1,h1,hs1⟩ := step_safe10147 z hs
    obtain ⟨z2,h2,hs2⟩ := ih z1 hs1
    exact ⟨z2, by simp [run0,h1,h2], hs2⟩

/-- Every total completion of the partial table runs forever from blank. -/
theorem never10147 (m : Machine) (hm : compatible table10147 m) : NeverHalts m := by
  intro n
  obtain ⟨z,hr,_⟩ := run0_safe10147 n ⟨0,[],[]⟩ start_safe10147
  have hproj : (zrun table10147 n start).map project = some z := by
    rw [run_project]
    simpa [start, project] using hr
  cases hrun : zrun table10147 n start with
  | none => simp [hrun] at hproj
  | some z' =>
    have H := zrun_sound table10147 m hm n start z' hrun
    rw [start_embed] at H
    have H' : run m n (emptyAt 0) = some (embed z') := by simpa [emptyAt] using H
    simp [H']

/-- E1=1LF residual 14341. The row-major FAR code table has its sole
    unassigned slot at B1 (code 24). -/
def table14341 : PartialMachine :=
  FAR.fromCodes [7,0,11,24,13,0,17,11,14,22,22,0]

/-- Safety invariant: whenever the control is A, the immediate right
    neighbor is blank; whenever it is B, the scanned cell is blank. F need
    not satisfy a right-neighbor condition. -/
def safe14341 (z : Z0) : Prop :=
  (z.q.val = 0 → z.r.headD false = false) ∧
  (z.q.val = 1 → z.l.headD false = false)

theorem start_safe14341 : safe14341 ⟨0,[],[]⟩ := by
  simp [safe14341]

/-- The exact 12-slot table preserves the invariant and never queries B1. -/
theorem step_safe14341 (z : Z0) (hz : safe14341 z) :
    ∃ z', step0 table14341 z = some z' ∧ safe14341 z' := by
  rcases z with ⟨q,l,r⟩
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 := by omega
  rcases hq with hq|hq|hq|hq|hq|hq
  · have hq' : q = (0 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (1 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (2 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (3 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (4 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega
  · have hq' : q = (5 : Fin 6) := Fin.ext hq
    subst q
    cases hb : l.headD false <;> cases hr : r.headD false <;>
      simp_all [safe14341, step0, table14341, FAR.fromCodes, move0] <;> omega

theorem run0_safe14341 (n : Nat) (z : Z0) (hs : safe14341 z) :
    ∃ z', run0 table14341 n z = some z' ∧ safe14341 z' := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,hs⟩
  | succ n ih =>
    obtain ⟨z1,h1,hs1⟩ := step_safe14341 z hs
    obtain ⟨z2,h2,hs2⟩ := ih z1 hs1
    exact ⟨z2, by simp [run0,h1,h2], hs2⟩

/-- Every total completion of the partial table runs forever from blank. -/
theorem never14341 (m : Machine) (hm : compatible table14341 m) : NeverHalts m := by
  intro n
  obtain ⟨z,hr,_⟩ := run0_safe14341 n ⟨0,[],[]⟩ start_safe14341
  have hproj : (zrun table14341 n start).map project = some z := by
    rw [run_project]
    simpa [start, project] using hr
  cases hrun : zrun table14341 n start with
  | none => simp [hrun] at hproj
  | some z' =>
    have H := zrun_sound table14341 m hm n start z' hrun
    rw [start_embed] at H
    have H' : run m n (emptyAt 0) = some (embed z') := by simpa [emptyAt] using H
    simp [H']

/-- Canonical weighted Cover adapter for the E1=1LE residual 10147. -/
theorem cover10147 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,0,17,20,14,19,5,0]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible table10147 m := by simpa [table10147] using hm
  exact weighted_of_never B m (never10147 m h)

#print axioms cover10147

/-- Canonical weighted Cover adapter for the E1=1LF residual 14341. -/
theorem cover14341 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,0,17,11,14,22,22,0]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible table14341 m := by simpa [table14341] using hm
  exact weighted_of_never B m (never14341 m h)

#print axioms cover14341
theorem cover (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,0,17,20,14,19,5,0]) ∧
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,0,17,11,14,22,22,0]) := by
  exact ⟨cover10147 B, cover14341 B⟩

#print axioms cover
end BB6.Agent20Raw132LDLEPair

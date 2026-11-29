import LastHole

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent40Raw34SparseEndgame
open BB6Coverage BB6.Agent50Raw34Plan

/-- The only residual obligations are exact partial tables in the sparse bank. -/
abbrev Good (sparse : List (List Nat)) (m : Machine) : Prop :=
  DecidedBelow 128 m ∨ ExplicitResidual sparse m

def sparseCheck (sparse : List (List Nat)) (p : PartialMachine) (j : Nat) : Bool :=
  match sparse[j]? with
  | none => false
  | some row => sameTable p (table row)

theorem sparse_sound (sparse : List (List Nat)) (p : PartialMachine) (j : Nat)
    (h : sparseCheck sparse p j = true) : Cover (Good sparse) p := by
  cases hr : sparse[j]? with
  | none => simp [sparseCheck, hr] at h
  | some row =>
    have he : sameTable p (table row) = true := by
      simpa only [sparseCheck, hr] using h
    rw [sameTable_sound p (table row) he]
    exact .leaf _ (fun m hm => Or.inr ⟨j, row, hr, hm⟩)

theorem basic_sound (sparse : List (List Nat)) (p : PartialMachine) (c : Cert)
    (h : certCheck 128 p c = true) : Cover (Good sparse) p :=
  .leaf _ (fun m hm => Or.inl ((cert_sound 128 p c h).sound m hm))

inductive ChildWitness where
  | basic (cert : Cert)
  | last (slot : Slot) (cert : Cert)
  | sparse (index : Nat)

/-- A last-hole witness checks the HALT child only. All 24 ordinary
    completions are nonhalting if every other slot is an ordinary move. -/
def childCheck (sparse : List (List Nat)) (p : PartialMachine) : ChildWitness → Bool
  | .basic c => certCheck 128 p c
  | .last s c => allOtherOrdinary p s && certCheck 128 (refine p s none) c
  | .sparse j => sparseCheck sparse p j

theorem child_sound (sparse : List (List Nat)) (p : PartialMachine) (w : ChildWitness)
    (h : childCheck sparse p w = true) : Cover (Good sparse) p := by
  cases w with
  | basic c => exact basic_sound sparse p c h
  | sparse j => exact sparse_sound sparse p j h
  | last s c =>
    have hh : allOtherOrdinary p s = true ∧ certCheck 128 (refine p s none) c = true := by
      simpa only [childCheck, Bool.and_eq_true] using h
    exact lastHole_cover p s hh.1 (fun _ hn => Or.inl (Or.inl hn))
      (basic_sound sparse (refine p s none) c hh.2)

inductive RowWitness where
  | sparse (index : Nat)
  | branch (slot : Slot) (children : List ChildWitness)

def rowCheck (sparse : List (List Nat)) (p : PartialMachine) : RowWitness → Bool
  | .sparse j => sparseCheck sparse p j
  | .branch s children =>
      decide (p s = none) && decide (children.length = choices.length) &&
        choices.all fun t =>
          match children[choices.idxOf t]? with
          | none => false
          | some w => childCheck sparse (refine p s t) w

theorem row_sound (sparse : List (List Nat)) (p : PartialMachine) (w : RowWitness)
    (h : rowCheck sparse p w = true) : Cover (Good sparse) p := by
  cases w with
  | sparse j => exact sparse_sound sparse p j h
  | branch s children =>
    have hh : (decide (p s = none) = true ∧ decide (children.length = choices.length) = true) ∧
        (choices.all fun t =>
          match children[choices.idxOf t]? with
          | none => false
          | some w => childCheck sparse (refine p s t) w) = true := by
      simpa only [rowCheck, Bool.and_eq_true] using h
    apply Cover.branch p s (of_decide_eq_true hh.1.1)
    intro t ht
    have hc := List.all_eq_true.mp hh.2 t ht
    cases hw : children[choices.idxOf t]? with
    | none => simp [hw] at hc
    | some w => exact child_sound sparse (refine p s t) w (by simpa only [hw] using hc)

structure Entry where
  codes : List Nat
  witness : RowWitness

def entryCheck (sparse : List (List Nat)) (e : Entry) : Bool :=
  rowCheck sparse (table e.codes) e.witness

theorem bank_sound (sparse : List (List Nat)) (entries : List Entry)
    (h : entries.all (entryCheck sparse) = true) (row : List Nat)
    (hr : row ∈ entries.map Entry.codes) : Cover (Good sparse) (table row) := by
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hr
  rw [← heq]
  exact row_sound sparse (table e.codes) e.witness (List.all_eq_true.mp h e he)

#print axioms sparse_sound
#print axioms basic_sound
#print axioms child_sound
#print axioms row_sound
#print axioms bank_sound
end BB6.Agent40Raw34SparseEndgame

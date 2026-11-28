import Raw54FARSlot

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FARSparse
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.FARQuick BB6.Agent8Raw54.FARSlot

/-- Sparse rows are untrusted redundant indices of the original masks. -/
structure SparseRows where
  zero : List (List Nat)
  one : List (List Nat)

def SparseRows.row (R : SparseRows) (a : Bool) (i : Nat) : List Nat :=
  (if a then R.one else R.zero)[i]?.getD []

def maskOf : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| maskOf is

theorem maskOf_mem {is : List Nat} {i : Nat} (h : (maskOf is).testBit i = true) : i ∈ is := by
  induction is with
  | nil => simp [maskOf] at h
  | cons j js ih =>
    simp only [maskOf,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl (by simpa [eq_comm] using h))
    · exact List.mem_cons.mpr (Or.inr (ih h))

def rowsCheck {d : Nat} (C : Data d) (R : SparseRows) : Bool :=
  (nodes d).all fun s => [false,true].all fun a =>
    decide (maskOf (R.row a (nodeCode s)) = C.mask a s)

theorem edge_mem {d : Nat} (C : Data d) (R : SparseRows) (hr : rowsCheck C R = true)
    {a : Bool} {s v : Node (Fin d)} (he : C.edge a s v) : nodeCode v ∈ R.row a (nodeCode s) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hr s (mem_nodes s)) a (by cases a <;> simp))
  apply maskOf_mem
  rw [hh]
  exact he

def codeMask {d : Nat} (C : Data d) (a : Bool) (i : Nat) : Nat :=
  (if a then C.masks1 else C.masks0)[i]?.getD 0

def sparseSlotCheck {d : Nat} (C : Data d) (R : SparseRows) (p : PartialMachine) (q : Fin 6) (a : Bool) : Bool :=
  match p (q,a) with
  | some (some mv) =>
    if mv.right then (List.finRange d).all fun l =>
      decide (C.edge a (some (l,q)) (some (C.push l mv.write,mv.next)))
    else (List.finRange d).all fun j => [false,true].all fun b =>
      (R.row b (nodeCode (some (j,mv.next)))).all fun v =>
        subsetMask (codeMask C mv.write v) (C.mask a (some (C.push j b,q)))
  | _ => (List.finRange d).all fun l => decide (C.edge a (some (l,q)) none)

theorem sparseSlotCheck_sound {d : Nat} (C : Data d) (R : SparseRows) (p : PartialMachine) (q : Fin 6) (a : Bool)
    (hr : rowsCheck C R = true) (h : sparseSlotCheck C R p q a = true) : slotCheck C p q a = true := by
  unfold sparseSlotCheck at h
  unfold slotCheck
  split at h <;> rename_i mv he
  · rw [he]
    split at h
    · rename_i hr
      simpa [hr] using h
    · rename_i hd
      simp only [hd]
      apply List.all_eq_true.mpr
      intro j hj
      apply List.all_eq_true.mpr
      intro b hb
      apply List.all_eq_true.mpr
      intro v hv
      by_cases he : C.edge b (some (j,mv.next)) v
      · simp only [he,ite_true]
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h j hj) b hb) (nodeCode v) (edge_mem C R hr he)
      · simp [he]
  · split
    · rename_i mv hm
      exact False.elim (he mv hm)
    · exact h

def sparseEnvelopeCheck (e : Envelope) (R : SparseRows) : Bool :=
  baseCheck e.data && rowsCheck e.data R && (List.finRange 6).all (fun q => [false,true].all fun a =>
    (List.range 25).all fun i =>
      if (e.allowed[slotIndex (q,a)]?.getD 0).testBit i then
        sparseSlotCheck e.data R (choiceTable i) q a
      else true)

theorem sparseEnvelopeCheck_sound (e : Envelope) (R : SparseRows) (h : sparseEnvelopeCheck e R = true) : e.check = true := by
  have hh := (Bool.and_eq_true _ _).mp h
  have hb := (Bool.and_eq_true _ _).mp hh.1
  apply slotEnvelopeCheck_sound
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨hb.1,?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro i hi
  have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hh.2 q hq) a ha) i hi
  by_cases hc : (e.allowed[slotIndex (q,a)]?.getD 0).testBit i = true
  · simp only [hc,ite_true] at hv ⊢
    exact sparseSlotCheck_sound _ _ _ _ _ hb.2 hv
  · simp [hc]

#print axioms maskOf_mem
#print axioms edge_mem
#print axioms sparseSlotCheck_sound
#print axioms sparseEnvelopeCheck_sound
end BB6.Agent8Raw54.FARSparse

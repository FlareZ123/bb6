import Raw132LDRunKernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LCRunKernel
open BB6.Agent2Raw132LDRunKernel (Block Stacks Edges Valid pref prepend prepend_pref valid_pop insertOK valid_insert popOptions pop_mem)

structure Plan where
  left : List Nat
  right : List Block
  steps : Nat
  deriving DecidableEq, Repr

def context (l : List Nat) (r : List Block) : Stacks := (l.take 1,r.take 2)
abbrev Planner := Stacks → Option Plan

def macroPlan (f : Planner) (l : List Nat) (r : List Block) : Option Plan :=
  f (context l r)

theorem context_pref (l : List Nat) (r : List Block) :
    context (pref l) (pref r) = context l r := by
  simp [context,pref,List.take_take]

def execute (p : Plan) (l : List Nat) (r : List Block) : Stacks :=
  (p.left ++ l.tail, p.right ++ r.tail.tail)

structure Certificate where
  states : List Stacks
  leftEdges : Edges Nat
  rightEdges : Edges Block

def checkState (f : Planner) (C : Certificate) (s : Stacks) : Bool :=
  match macroPlan f s.1 s.2 with
  | none => false
  | some p =>
    (popOptions C.leftEdges s.1).all fun lt =>
      (popOptions C.rightEdges s.2).all fun rt =>
        (popOptions C.rightEdges rt).all fun rtt =>
          insertOK C.leftEdges p.left lt && insertOK C.rightEdges p.right rtt &&
          C.states.contains (prepend p.left lt, prepend p.right rtt)

def check (f : Planner) (C : Certificate) : Bool :=
  C.states.contains ([],[]) && C.leftEdges.contains ([],[]) && C.rightEdges.contains ([],[]) &&
  C.states.all (checkState f C)

def Good (C : Certificate) (s : Stacks) : Prop :=
  (pref s.1, pref s.2) ∈ C.states ∧ Valid C.leftEdges s.1 ∧ Valid C.rightEdges s.2

theorem good_start (f : Planner) (C : Certificate) (hc : check f C = true) : Good C ([],[]) := by
  have h := (Bool.and_eq_true_iff.mp hc).1
  have h := (Bool.and_eq_true_iff.mp h).1
  have h := (Bool.and_eq_true_iff.mp h).1
  exact ⟨List.contains_iff_mem.mp h, .nil, .nil⟩

theorem good_step (f : Planner) (C : Certificate) (hc : check f C = true) (s : Stacks) (hs : Good C s) :
    ∃ p, macroPlan f s.1 s.2 = some p ∧ Good C (execute p s.1 s.2) := by
  rcases s with ⟨l,r⟩
  rcases hs with ⟨hm, hl, hr⟩
  have hc0 := Bool.and_eq_true_iff.mp hc
  have h3 := Bool.and_eq_true_iff.mp hc0.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have hL := List.contains_iff_mem.mp h2.2
  have hR := List.contains_iff_mem.mp h3.2
  obtain ⟨hlt, hle⟩ := valid_pop hL hl
  obtain ⟨hrt, hre⟩ := valid_pop hR hr
  obtain ⟨hrtt, hrte⟩ := valid_pop hR hrt
  have hh := List.all_eq_true.mp hc0.2 (pref l,pref r) hm
  unfold checkState macroPlan at hh
  simp only [context_pref] at hh
  cases hp : f (context l r) with
  | none => simp [hp] at hh
  | some p =>
    simp only [hp] at hh
    have h1 := List.all_eq_true.mp hh (pref l.tail) (pop_mem hle)
    have h2 := List.all_eq_true.mp h1 (pref r.tail) (pop_mem hre)
    have h3 := List.all_eq_true.mp h2 (pref r.tail.tail) (pop_mem hrte)
    refine ⟨p, hp, ?_⟩
    unfold Good execute
    have ha := Bool.and_eq_true_iff.mp h3
    have hb := Bool.and_eq_true_iff.mp ha.1
    refine ⟨?_, valid_insert _ _ hlt hb.1, valid_insert _ _ hrtt hb.2⟩
    have hh := List.contains_iff_mem.mp ha.2
    simpa only [prepend_pref] using hh

#print axioms good_step

end BB6.Agent2Raw132LCRunKernel

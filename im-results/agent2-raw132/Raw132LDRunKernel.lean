import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDRunKernel

abbrev Block := Nat × Nat
abbrev Stacks := List Nat × List Block

/-- A finite macro consumes the top left run and one or two right blocks,
    then prepends these new runs/blocks. Empty stacks denote blank tails. -/
structure Plan where
  left : List Nat
  right : List Block
  dropTwo : Bool := false
  deriving DecidableEq, Repr

def consume (ls : List Nat) (s d : Nat) (second : Option Block) : Plan :=
  if s > d then ⟨ls, [(2,s-d)], false⟩ else
  match second with
  | none => ⟨ls, [], false⟩
  | some (r',s') => ⟨ls, [(r'+2,s')], true⟩

def plan (k : Nat) (first second : Option Block) : Option Plan :=
  match first with
  | none => some ⟨[], [(k+3,3)], false⟩
  | some (r,s) =>
    if r = 2 then
      if s = 1 then
        if (second.map Prod.fst).getD 2 ≥ 2 then some ⟨[0,k+2],[],false⟩ else none
      else if s ≥ 2 then some (consume [k+2] s 2 second) else none
    else if r = 3 then
      if s ≥ 3 then some (consume [1,k+2] s 3 second) else none
    else if r = 4 ∨ r = 5 then some ⟨[], [(k+3,s+r-2)],false⟩
    else if r ≥ 6 then some ⟨[], [(k+3,3),(r-5,s)],false⟩
    else none

def macroPlan (l : List Nat) (r : List Block) : Option Plan :=
  plan (l.headD 0) r.head? r.tail.head?

def execute (p : Plan) (l : List Nat) (r : List Block) : Stacks :=
  (p.left ++ l.tail, p.right ++ (if p.dropTwo then r.tail.tail else r.tail))

def macroStep (s : Stacks) : Option Stacks :=
  (macroPlan s.1 s.2).map (fun p => execute p s.1 s.2)

/-- Exact three-run prefixes, with no quotient of run lengths. -/
def pref {α : Type} (xs : List α) : List α := xs.take 3

def prepend {α : Type} (xs p : List α) : List α := (xs ++ p).take 3

theorem prepend_pref {α : Type} (xs ys : List α) :
    prepend xs (pref ys) = pref (xs ++ ys) := by
  unfold prepend pref
  rw [List.take_append, List.take_append, List.take_take]
  rw [Nat.min_eq_left (by omega : 3 - xs.length ≤ 3)]

theorem macroPlan_pref (l : List Nat) (r : List Block) :
    macroPlan (pref l) (pref r) = macroPlan l r := by
  cases l <;> cases r with
  | nil => rfl
  | cons a t => cases t <;> rfl

abbrev Edges (α : Type) := List (List α × List α)

/-- The edge language is checked along the entire stack, not merely its
    visible prefix. This makes each possible suffix after a pop explicit. -/
inductive Valid {α : Type} (E : Edges α) : List α → Prop where
  | nil : Valid E []
  | cons (a : α) (xs : List α) : Valid E xs →
      (pref (a::xs), pref xs) ∈ E → Valid E (a::xs)

theorem valid_pop {α : Type} {E : Edges α} (h0 : ([],[]) ∈ E)
    {xs : List α} (h : Valid E xs) :
    Valid E xs.tail ∧ (pref xs, pref xs.tail) ∈ E := by
  cases h with
  | nil => exact ⟨.nil, h0⟩
  | cons _ _ hv he => exact ⟨hv, he⟩

def insertOK {α : Type} [DecidableEq α] (E : Edges α) (xs p : List α) : Bool :=
  match xs with
  | [] => true
  | a::ys => insertOK E ys p && E.contains (prepend (a::ys) p, prepend ys p)

theorem valid_insert {α : Type} [DecidableEq α] {E : Edges α}
    (xs ys : List α) (h : Valid E ys) (hc : insertOK E xs (pref ys) = true) :
    Valid E (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    have hh := Bool.and_eq_true_iff.mp hc
    have he := List.contains_iff_mem.mp hh.2
    rw [prepend_pref, prepend_pref] at he
    exact .cons a (xs++ys) (ih hh.1) he

def popOptions {α : Type} [DecidableEq α] (E : Edges α) (p : List α) : List (List α) :=
  (E.filter (fun x => x.1 == p)).map Prod.snd

theorem pop_mem {α : Type} [DecidableEq α] {E : Edges α} {p q : List α}
    (h : (p,q) ∈ E) : q ∈ popOptions E p := by
  apply List.mem_map.mpr
  exact ⟨(p,q), List.mem_filter.mpr ⟨h,by simp⟩, rfl⟩

structure Certificate where
  states : List Stacks
  leftEdges : Edges Nat
  rightEdges : Edges Block


def checkState (C : Certificate) (s : Stacks) : Bool :=
  match macroPlan s.1 s.2 with
  | none => false
  | some p =>
    (popOptions C.leftEdges s.1).all fun lt =>
      (popOptions C.rightEdges s.2).all fun rt =>
        (popOptions C.rightEdges rt).all fun rtt =>
          let tail := if p.dropTwo then rtt else rt
          insertOK C.leftEdges p.left lt && insertOK C.rightEdges p.right tail &&
          C.states.contains (prepend p.left lt, prepend p.right tail)

def check (C : Certificate) : Bool :=
  C.states.contains ([],[]) && C.leftEdges.contains ([],[]) && C.rightEdges.contains ([],[]) &&
  C.states.all (checkState C)

def Good (C : Certificate) (s : Stacks) : Prop :=
  (pref s.1, pref s.2) ∈ C.states ∧ Valid C.leftEdges s.1 ∧ Valid C.rightEdges s.2

theorem good_start (C : Certificate) (hc : check C = true) : Good C ([],[]) := by
  have h := (Bool.and_eq_true_iff.mp hc).1
  have h := (Bool.and_eq_true_iff.mp h).1
  have h := (Bool.and_eq_true_iff.mp h).1
  exact ⟨List.contains_iff_mem.mp h, .nil, .nil⟩

theorem good_step (C : Certificate) (hc : check C = true) (s : Stacks) (hs : Good C s) :
    ∃ p, macroPlan s.1 s.2 = some p ∧ Good C (execute p s.1 s.2) := by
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
  unfold checkState at hh
  simp only [macroPlan_pref] at hh
  cases hp : macroPlan l r with
  | none => simp [hp] at hh
  | some p =>
    simp only [hp] at hh
    have h1 := List.all_eq_true.mp hh (pref l.tail) (pop_mem hle)
    have h2 := List.all_eq_true.mp h1 (pref r.tail) (pop_mem hre)
    have h3 := List.all_eq_true.mp h2 (pref r.tail.tail) (pop_mem hrte)
    refine ⟨p, rfl, ?_⟩
    unfold Good execute
    cases hdrop : p.dropTwo <;> simp only [hdrop, Bool.false_eq_true, ite_false, ite_true] at h3 ⊢
    all_goals
      have ha := Bool.and_eq_true_iff.mp h3
      have hb := Bool.and_eq_true_iff.mp ha.1
      refine ⟨?_, valid_insert _ _ hlt hb.1, ?_⟩
      · have hh := List.contains_iff_mem.mp ha.2
        simpa only [prepend_pref] using hh
      · first | exact valid_insert _ _ hrt hb.2 | exact valid_insert _ _ hrtt hb.2

#print axioms good_step

end BB6.Agent2Raw132LDRunKernel

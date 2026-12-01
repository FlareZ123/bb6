import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2RunStackGeneric
abbrev Block := Nat × Nat
abbrev Stacks := Nat × List Nat × List Block
abbrev Edges (α : Type) := List (List α × List α)

def pref (d : Nat) (xs : List α) : List α := xs.take d

def prepend (d : Nat) (xs p : List α) : List α := (xs ++ p).take d

theorem prepend_pref (d : Nat) (xs ys : List α) :
    prepend d xs (pref d ys) = pref d (xs ++ ys) := by
  unfold prepend pref
  rw [List.take_append, List.take_append, List.take_take]
  rw [Nat.min_eq_left (by omega : d - xs.length ≤ d)]

inductive Valid (d : Nat) (E : Edges α) : List α → Prop where
  | nil : Valid d E []
  | cons (a : α) (xs : List α) : Valid d E xs →
      (pref d (a::xs), pref d xs) ∈ E → Valid d E (a::xs)

theorem valid_pop {d : Nat} {E : Edges α} (h0 : ([],[]) ∈ E)
    {xs : List α} (h : Valid d E xs) :
    Valid d E xs.tail ∧ (pref d xs, pref d xs.tail) ∈ E := by
  cases h with
  | nil => exact ⟨.nil, by simpa [pref] using h0⟩
  | cons _ _ hv he => exact ⟨hv, he⟩

def insertOK (d : Nat) [DecidableEq α] (E : Edges α) (xs p : List α) : Bool :=
  match xs with
  | [] => true
  | a::ys => insertOK d E ys p && E.contains (prepend d (a::ys) p, prepend d ys p)

theorem valid_insert {d : Nat} [DecidableEq α] {E : Edges α}
    (xs ys : List α) (h : Valid d E ys) (hc : insertOK d E xs (pref d ys) = true) :
    Valid d E (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    have hh := Bool.and_eq_true_iff.mp hc
    have he := List.contains_iff_mem.mp hh.2
    rw [prepend_pref, prepend_pref] at he
    exact .cons a (xs++ys) (ih hh.1) he

def popOptions [DecidableEq α] (E : Edges α) (p : List α) : List (List α) :=
  (E.filter (fun x => x.1 == p)).map Prod.snd

theorem pop_mem [DecidableEq α] {E : Edges α} {p q : List α}
    (h : (p,q) ∈ E) : q ∈ popOptions E p := by
  apply List.mem_map.mpr
  exact ⟨(p,q), List.mem_filter.mpr ⟨h,by simp⟩, rfl⟩

def popN [DecidableEq α] (E : Edges α) : Nat → List α → List (List α)
  | 0, p => [p]
  | n+1, p => (popOptions E p).flatMap (popN E n)

theorem valid_popN {d : Nat} [DecidableEq α] {E : Edges α}
    (h0 : ([],[]) ∈ E) (n : Nat) (xs : List α) (h : Valid d E xs) :
    Valid d E (xs.drop n) ∧ pref d (xs.drop n) ∈ popN E n (pref d xs) := by
  induction n generalizing xs with
  | zero => simp [popN, h]
  | succ n ih =>
    obtain ⟨hv,he⟩ := valid_pop h0 h
    obtain ⟨hv',hm⟩ := ih xs.tail hv
    rw [show xs.drop (n+1) = xs.tail.drop n by cases xs <;> simp]
    exact ⟨hv', List.mem_flatMap.mpr ⟨_,pop_mem he,hm⟩⟩

structure Plan where
  phase : Nat
  dl : Nat
  dr : Nat
  left : List Nat
  right : List Block
  steps : Nat
  deriving DecidableEq, Repr

structure Certificate where
  depth : Nat
  ctxL : Nat
  ctxR : Nat
  states : List Stacks
  leftEdges : Edges Nat
  rightEdges : Edges Block
  plans : List (Stacks × Plan)

def context (C : Certificate) (s : Stacks) : Stacks :=
  (s.1, s.2.1.take C.ctxL, s.2.2.take C.ctxR)

def statePref (C : Certificate) (s : Stacks) : Stacks :=
  (s.1, pref C.depth s.2.1, pref C.depth s.2.2)

theorem context_pref (C : Certificate) (hl : C.ctxL ≤ C.depth) (hr : C.ctxR ≤ C.depth)
    (s : Stacks) : context C (statePref C s) = context C s := by
  simp [context,statePref,pref,List.take_take,Nat.min_eq_left hl,Nat.min_eq_left hr]

def lookup (s : Stacks) : List (Stacks × Plan) → Option Plan
  | [] => none
  | (a,p)::xs => if a = s then some p else lookup s xs

theorem lookup_mem {s : Stacks} {p : Plan} {xs : List (Stacks × Plan)}
    (h : lookup s xs = some p) : (s,p) ∈ xs := by
  induction xs with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a,b⟩
    by_cases he : a = s
    · subst a
      simp [lookup] at h
      subst b
      exact List.Mem.head _
    · have h' : lookup s tl = some p := by simpa [lookup,he] using h
      exact List.Mem.tail _ (ih h')

def macroPlan (C : Certificate) (s : Stacks) : Option Plan := lookup (context C s) C.plans

def execute (p : Plan) (s : Stacks) : Stacks :=
  (p.phase, p.left ++ s.2.1.drop p.dl, p.right ++ s.2.2.drop p.dr)

def checkState (C : Certificate) (s : Stacks) : Bool :=
  match macroPlan C s with
  | none => false
  | some p =>
    decide (p.dl ≤ C.ctxL ∧ p.dr ≤ C.ctxR ∧ 0 < p.steps) &&
      (popN C.leftEdges p.dl s.2.1).all fun lt =>
        (popN C.rightEdges p.dr s.2.2).all fun rt =>
          insertOK C.depth C.leftEdges p.left lt && insertOK C.depth C.rightEdges p.right rt &&
          C.states.contains (p.phase, prepend C.depth p.left lt, prepend C.depth p.right rt)

def check (C : Certificate) : Bool :=
  decide (C.ctxL ≤ C.depth ∧ C.ctxR ≤ C.depth) &&
  C.states.contains (0,[],[]) && C.leftEdges.contains ([],[]) && C.rightEdges.contains ([],[]) &&
  C.states.all (checkState C)

def Good (C : Certificate) (s : Stacks) : Prop :=
  statePref C s ∈ C.states ∧ Valid C.depth C.leftEdges s.2.1 ∧ Valid C.depth C.rightEdges s.2.2

theorem good_start (C : Certificate) (hc : check C = true) : Good C (0,[],[]) := by
  have h := (Bool.and_eq_true_iff.mp hc).1
  have h := (Bool.and_eq_true_iff.mp h).1
  have h := (Bool.and_eq_true_iff.mp h).1
  exact ⟨by simpa [statePref,pref] using List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2, .nil, .nil⟩

theorem good_step (C : Certificate) (hc : check C = true) (s : Stacks) (hs : Good C s) :
    ∃ p, macroPlan C s = some p ∧ (p.dl ≤ C.ctxL ∧ p.dr ≤ C.ctxR ∧ 0 < p.steps) ∧
      Good C (execute p s) := by
  rcases s with ⟨q,l,r⟩
  rcases hs with ⟨hm, hl, hr⟩
  have hc0 := Bool.and_eq_true_iff.mp hc
  have h3 := Bool.and_eq_true_iff.mp hc0.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  have hctx := of_decide_eq_true h1.1
  have hL := List.contains_iff_mem.mp h2.2
  have hR := List.contains_iff_mem.mp h3.2
  have hh := List.all_eq_true.mp hc0.2 (statePref C (q,l,r)) hm
  unfold checkState macroPlan at hh
  simp only [context_pref C hctx.1 hctx.2] at hh
  cases hp : lookup (context C (q,l,r)) C.plans with
  | none => simp [hp] at hh
  | some p =>
    simp only [hp] at hh
    have hpp := Bool.and_eq_true_iff.mp hh
    have hg := of_decide_eq_true hpp.1
    obtain ⟨hlt,hle⟩ := valid_popN hL p.dl l hl
    obtain ⟨hrt,hre⟩ := valid_popN hR p.dr r hr
    have ha := List.all_eq_true.mp hpp.2 (pref C.depth (l.drop p.dl)) hle
    have hb := List.all_eq_true.mp ha (pref C.depth (r.drop p.dr)) hre
    have hc1 := Bool.and_eq_true_iff.mp hb
    have hc2 := Bool.and_eq_true_iff.mp hc1.1
    refine ⟨p,hp,hg,?_,valid_insert _ _ hlt hc2.1,valid_insert _ _ hrt hc2.2⟩
    have hmem := List.contains_iff_mem.mp hc1.2
    simpa only [statePref,execute,prepend_pref] using hmem

#print axioms good_step
end BB6.Agent2RunStackGeneric

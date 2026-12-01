import Raw132RunStackGeneric

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2RunStackFast
open BB6.Agent2RunStackGeneric (Block Stacks Plan pref prepend prepend_pref)

instance : Ord Block where
  compare a b := (compare a.1 b.1).then (compare a.2 b.2)

instance : Ord Stacks where
  compare a b := (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

/-- The order only routes lookup; equality is checked at the selected node.
    Soundness requires no ordering hypothesis on the supplied certificate. -/
inductive Dict (κ ν : Type) where
  | empty
  | node (key : κ) (val : ν) (left right : Dict κ ν)
  deriving Repr

def Dict.find [DecidableEq κ] [Ord κ] (T : Dict κ ν) (k : κ) : Option ν :=
  match T with
  | .empty => none
  | .node a v l r => if k = a then some v else if compare k a = .lt then l.find k else r.find k

def Dict.all (T : Dict κ ν) (f : κ → ν → Bool) : Bool :=
  match T with
  | .empty => true
  | .node a v l r => f a v && l.all f && r.all f

theorem Dict.all_find [DecidableEq κ] [Ord κ] (T : Dict κ ν) (f : κ → ν → Bool)
    {k : κ} {v : ν} (ha : T.all f = true) (hf : T.find k = some v) : f k v = true := by
  induction T with
  | empty => simp [Dict.find] at hf
  | node a w l r il ir =>
    have h := Bool.and_eq_true_iff.mp ha
    have hl := Bool.and_eq_true_iff.mp h.1
    by_cases he : k = a
    · subst k
      have hv : w = v := by simpa [Dict.find] using hf
      subst v
      exact hl.1
    · by_cases hc : compare k a = .lt
      · exact il hl.2 (by simpa [Dict.find,he,hc] using hf)
      · exact ir h.2 (by simpa [Dict.find,he,hc] using hf)

def next [DecidableEq α] [Ord α] (E : Dict (List α) (List (List α))) (p : List α) : List (List α) :=
  (E.find p).getD []

inductive Valid [DecidableEq α] [Ord α] (d : Nat) (E : Dict (List α) (List (List α))) : List α → Prop where
  | nil : Valid d E []
  | cons (a : α) (xs : List α) : Valid d E xs →
      pref d xs ∈ next E (pref d (a::xs)) → Valid d E (a::xs)

theorem valid_pop [DecidableEq α] [Ord α] {d : Nat} {E : Dict (List α) (List (List α))}
    (h0 : [] ∈ next E []) {xs : List α} (h : Valid d E xs) :
    Valid d E xs.tail ∧ pref d xs.tail ∈ next E (pref d xs) := by
  cases h with
  | nil => exact ⟨.nil,by simpa [pref] using h0⟩
  | cons _ _ hv he => exact ⟨hv,he⟩

def insertOK (d : Nat) [DecidableEq α] [Ord α] (E : Dict (List α) (List (List α)))
    (xs p : List α) : Bool :=
  match xs with
  | [] => true
  | a::ys => insertOK d E ys p && (next E (prepend d (a::ys) p)).contains (prepend d ys p)

theorem valid_insert [DecidableEq α] [Ord α] {d : Nat} {E : Dict (List α) (List (List α))}
    (xs ys : List α) (h : Valid d E ys) (hc : insertOK d E xs (pref d ys) = true) :
    Valid d E (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    have hh := Bool.and_eq_true_iff.mp hc
    have he := List.contains_iff_mem.mp hh.2
    rw [prepend_pref,prepend_pref] at he
    exact .cons a (xs++ys) (ih hh.1) he

def popN [DecidableEq α] [Ord α] (E : Dict (List α) (List (List α))) : Nat → List α → List (List α)
  | 0,p => [p]
  | n+1,p => (next E p).flatMap (popN E n)

theorem valid_popN [DecidableEq α] [Ord α] {d : Nat} {E : Dict (List α) (List (List α))}
    (h0 : [] ∈ next E []) (n : Nat) (xs : List α) (h : Valid d E xs) :
    Valid d E (xs.drop n) ∧ pref d (xs.drop n) ∈ popN E n (pref d xs) := by
  induction n generalizing xs with
  | zero => simp [popN,h]
  | succ n ih =>
    obtain ⟨hv,he⟩ := valid_pop h0 h
    obtain ⟨hv',hm⟩ := ih xs.tail hv
    rw [show xs.drop (n+1) = xs.tail.drop n by cases xs <;> simp]
    exact ⟨hv',List.mem_flatMap.mpr ⟨_,he,hm⟩⟩

structure Certificate where
  depth : Nat
  ctxL : Nat
  ctxR : Nat
  states : Dict Stacks Unit
  leftEdges : Dict (List Nat) (List (List Nat))
  rightEdges : Dict (List Block) (List (List Block))
  plans : Dict Stacks Plan

def context (C : Certificate) (s : Stacks) : Stacks :=
  (s.1,s.2.1.take C.ctxL,s.2.2.take C.ctxR)

def statePref (C : Certificate) (s : Stacks) : Stacks :=
  (s.1,pref C.depth s.2.1,pref C.depth s.2.2)

theorem context_pref (C : Certificate) (hl : C.ctxL ≤ C.depth) (hr : C.ctxR ≤ C.depth) (s : Stacks) :
    context C (statePref C s) = context C s := by
  simp [context,statePref,pref,List.take_take,Nat.min_eq_left hl,Nat.min_eq_left hr]

def macroPlan (C : Certificate) (s : Stacks) : Option Plan := C.plans.find (context C s)

def execute (p : Plan) (s : Stacks) : Stacks :=
  (p.phase,p.left ++ s.2.1.drop p.dl,p.right ++ s.2.2.drop p.dr)

def has (C : Certificate) (s : Stacks) : Bool := (C.states.find s).isSome

def checkState (C : Certificate) (s : Stacks) : Bool :=
  match macroPlan C s with
  | none => false
  | some p =>
    decide (p.dl ≤ C.ctxL ∧ p.dr ≤ C.ctxR ∧ 0 < p.steps) &&
      (popN C.leftEdges p.dl s.2.1).all fun lt =>
        (popN C.rightEdges p.dr s.2.2).all fun rt =>
          insertOK C.depth C.leftEdges p.left lt && insertOK C.depth C.rightEdges p.right rt &&
          has C (p.phase,prepend C.depth p.left lt,prepend C.depth p.right rt)

def check (C : Certificate) : Bool :=
  decide (C.ctxL ≤ C.depth ∧ C.ctxR ≤ C.depth) &&
  has C (0,[],[]) && (next C.leftEdges []).contains [] && (next C.rightEdges []).contains [] &&
  C.states.all (fun s _ => checkState C s)

def Good (C : Certificate) (s : Stacks) : Prop :=
  has C (statePref C s) = true ∧ Valid C.depth C.leftEdges s.2.1 ∧ Valid C.depth C.rightEdges s.2.2

theorem good_start (C : Certificate) (hc : check C = true) : Good C (0,[],[]) := by
  have h := (Bool.and_eq_true_iff.mp hc).1
  have h := (Bool.and_eq_true_iff.mp h).1
  have h := (Bool.and_eq_true_iff.mp h).1
  exact ⟨by simpa [statePref,pref] using (Bool.and_eq_true_iff.mp h).2, .nil,.nil⟩

theorem good_step (C : Certificate) (hc : check C = true) (s : Stacks) (hs : Good C s) :
    ∃ p, macroPlan C s = some p ∧ (p.dl ≤ C.ctxL ∧ p.dr ≤ C.ctxR ∧ 0 < p.steps) ∧
      Good C (execute p s) := by
  rcases s with ⟨q,l,r⟩
  rcases hs with ⟨hm,hl,hr⟩
  have hc0 := Bool.and_eq_true_iff.mp hc
  have h3 := Bool.and_eq_true_iff.mp hc0.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  have hctx := of_decide_eq_true h1.1
  have hL := List.contains_iff_mem.mp h2.2
  have hR := List.contains_iff_mem.mp h3.2
  have hh : checkState C (statePref C (q,l,r)) = true := by
    unfold has at hm
    cases h : C.states.find (statePref C (q,l,r)) with
    | none => simp [h] at hm
    | some u => exact C.states.all_find _ hc0.2 h
  unfold checkState macroPlan at hh
  simp only [context_pref C hctx.1 hctx.2] at hh
  cases hp : C.plans.find (context C (q,l,r)) with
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
    simpa only [statePref,execute,prepend_pref] using hc1.2

#print axioms good_step
end BB6.Agent2RunStackFast

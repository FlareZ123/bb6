import F258Macro
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
namespace BB6.Agent46F258.Abstract
open BB6Coverage BB6.Agent46F258 BB6.Agent13BlankDelay

structure DFA (n : Nat) where
  blank : Fin n
  push : Fin n → Bool → Fin n

def DFA.word (d : DFA n) (w : List Bool) (s : Fin n) : Fin n :=
  w.foldr (fun b x => d.push x b) s

def DFA.summary (d : DFA n) (w : List Bool) : Fin n := d.word w d.blank

theorem DFA.summary_append (d : DFA n) (u v : List Bool) :
    d.summary (u++v) = d.word u (d.summary v) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, DFA.summary, DFA.word,List.foldr_cons] at *; rw [ih]

structure Cert (n m : Nat) where
  left : DFA n
  right : DFA m
  ok : Bool → Fin n → Fin m → Bool -- false = A, true = E

def Cert.inv (c : Cert n m) : Frame → Prop
  | .a l r => c.ok false (c.left.summary l) (c.right.summary r) = true
  | .e l r => c.ok true (c.left.summary l) (c.right.summary r) = true

structure Rule where
  mode : Bool
  lIn : List Bool
  rIn : List Bool
  next : Bool
  lOut : List Bool
  rOut : List Bool
  deriving DecidableEq

def rules : List Rule :=
  [⟨false,[],[true],false,[false],[]⟩,
   ⟨false,[],[false,true,false],false,[true,false,true],[]⟩,
   ⟨false,[],[false,true,true],true,[false,true],[false]⟩,
   ⟨false,[],[false,false,true],true,[true,true],[true]⟩,
   ⟨false,[],[false,false,false,false],true,[false,true,true],[false]⟩,
   ⟨true,[true],[],true,[],[true]⟩,
   ⟨true,[false,true,true],[],true,[],[true,false,true]⟩,
   ⟨true,[false,true,false],[],true,[false],[false,true]⟩,
   ⟨true,[false,false],[],false,[true],[true]⟩]

def Rule.check (c : Cert n m) (r : Rule) (l : Fin n) (s : Fin m) : Bool :=
  !c.ok r.mode (c.left.word r.lIn l) (c.right.word r.rIn s) ||
  c.ok r.next (c.left.word r.lOut l) (c.right.word r.rOut s)

def check (c : Cert n m) : Bool :=
  (c.left.push c.left.blank false == c.left.blank) &&
  (c.right.push c.right.blank false == c.right.blank) &&
  c.ok true (c.left.summary [false,true,true]) (c.right.summary [false]) &&
  (List.finRange n).all (fun l => (List.finRange m).all (fun r =>
    !c.ok false l (c.right.word [false,false,false,true] r) &&
      rules.all (fun rule => rule.check c l r)))

theorem all_pairs {c : Cert n m} (h : check c = true) (l : Fin n) (r : Fin m) :
    c.ok false l (c.right.word [false,false,false,true] r) = false ∧
    ∀ rule ∈ rules, rule.check c l r = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
  exact h.2 l (List.mem_finRange l) r (List.mem_finRange r)

theorem applyRule {c : Cert n m} (h : check c = true) {rule : Rule} (hr : rule ∈ rules)
    (l : Fin n) (r : Fin m)
    (hi : c.ok rule.mode (c.left.word rule.lIn l) (c.right.word rule.rIn r) = true) :
    c.ok rule.next (c.left.word rule.lOut l) (c.right.word rule.rOut r) = true := by
  have h' := (all_pairs h l r).2 rule hr
  simp only [Rule.check,hi,Bool.not_true,Bool.false_or] at h'
  exact h'

theorem blank_left {c : Cert n m} (h : check c = true) :
    c.left.push c.left.blank false = c.left.blank := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1

theorem blank_right {c : Cert n m} (h : check c = true) :
    c.right.push c.right.blank false = c.right.blank := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.2

theorem seed_inv {c : Cert n m} (h : check c = true) : c.inv seed := by
  simp only [check,Bool.and_eq_true] at h
  exact h.1.2

theorem safe {c : Cert n m} (h : check c = true) (x : Frame) (hi : c.inv x) :
    (advance x).isSome = true := by
  fun_cases advance x <;> try rfl
  rename_i l r
  have hb := (all_pairs h (c.left.summary l) (c.right.summary r)).1
  simp only [Cert.inv,DFA.summary,DFA.word,List.foldr_cons,List.foldr_nil] at hi hb
  rw [hi] at hb
  contradiction

theorem step {c : Cert n m} (h : check c = true) (x y : Frame) (k : Nat)
    (hi : c.inv x) (ha : advance x = some (k,y)) : c.inv y := by
  fun_cases advance x <;> simp only [advance,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ha
  all_goals obtain ⟨rfl,rfl⟩ := ha
  all_goals simp only [Cert.inv,DFA.summary,DFA.word,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at hi ⊢
  case case1 =>
    rename_i l r
    have H := applyRule h (rule := rules[0]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case2 =>
    rename_i l r
    have H := applyRule h (rule := rules[1]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case3 =>
    rename_i l
    have H := applyRule h (rule := rules[1]) (by decide) (c.left.summary l) c.right.blank
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case4 =>
    rename_i l r
    have H := applyRule h (rule := rules[2]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case5 =>
    rename_i l r
    have H := applyRule h (rule := rules[3]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case7 =>
    rename_i l r
    have H := applyRule h (rule := rules[4]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case8 =>
    rename_i l
    have H := applyRule h (rule := rules[4]) (by decide) (c.left.summary l) c.right.blank
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case9 =>
    rename_i l
    have H := applyRule h (rule := rules[4]) (by decide) (c.left.summary l) c.right.blank
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case10 =>
    rename_i l
    have H := applyRule h (rule := rules[4]) (by decide) (c.left.summary l) c.right.blank
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case11 =>
    rename_i l
    have H := applyRule h (rule := rules[4]) (by decide) (c.left.summary l) c.right.blank
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case12 =>
    rename_i l r
    have H := applyRule h (rule := rules[5]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case13 =>
    rename_i l r
    have H := applyRule h (rule := rules[6]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case14 =>
    rename_i l r
    have H := applyRule h (rule := rules[7]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case15 =>
    rename_i r
    have H := applyRule h (rule := rules[7]) (by decide) c.left.blank (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case16 =>
    rename_i l r
    have H := applyRule h (rule := rules[8]) (by decide) (c.left.summary l) (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case17 =>
    rename_i r
    have H := applyRule h (rule := rules[8]) (by decide) c.left.blank (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi
  case case18 =>
    rename_i r
    have H := applyRule h (rule := rules[8]) (by decide) c.left.blank (c.right.summary r)
    simp only [rules,List.getElem_cons_zero,List.getElem_cons_succ,Rule.mode,Rule.lIn,Rule.rIn,Rule.next,Rule.lOut,Rule.rOut,DFA.word,DFA.summary,List.foldr_cons,List.foldr_nil,blank_left h,blank_right h] at H
    exact H hi

theorem never {c : Cert n m} (h : check c = true) (M : Machine) (hm : compatible table M) : NeverHalts M :=
  never_of_invariant c.inv (seed_inv h) (safe h) (step h) M hm

#print axioms never
end BB6.Agent46F258.Abstract

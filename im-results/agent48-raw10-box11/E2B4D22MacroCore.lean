import SweepPumping
import Box11BranchCore

namespace BB6.Agent48RunStack
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Left symbols are 10*(positive one-run length)+positive zero gap.
Right symbols encode 1^(s-1)01, with 0 reserved for the empty stack. -/
def decodeL : List Nat → List Bool
  | [] => []
  | x::xs => List.replicate (x/10) true ++ List.replicate (x%10) false ++ decodeL xs
def decodeR : List Nat → List Bool
  | [] => []
  | x::xs => List.replicate (x-1) true ++ [false,true] ++ decodeR xs

theorem decodeL_append (a b : List Nat) : decodeL (a++b) = decodeL a ++ decodeL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [decodeL,ih,List.append_assoc]
theorem decodeR_append (a b : List Nat) : decodeR (a++b) = decodeR a ++ decodeR b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [decodeR,ih,List.append_assoc]

def cfg (l r : List Nat) : Z0 := ⟨0,decodeL l,decodeR r⟩

/-- Finite graph accepting stack words, read nearest-to-head first.
No assumption that the generator found a complete n-gram graph is needed. -/
structure Node where
  sym : Nat
  next : List Nat
  prev : List Nat
  deriving Inhabited

abbrev Graph := Nat → Node

inductive Rep (g : Graph) : Nat → List Nat → Prop
  | nil (i : Nat) (h : (g i).sym = 0) : Rep g i []
  | cons (i j x : Nat) (xs : List Nat)
      (hn : x ≠ 0) (hx : (g i).sym = x)
      (he : j ∈ (g i).next) (ht : Rep g j xs) : Rep g i (x::xs)

/-- Verify a literal prefix for every path of the supplied graph. -/
def guard (g : Graph) (i : Nat) : List Nat → Bool → Bool
  | [], e => !e || (g i).sym == 0
  | x::xs, e => (x != 0) && ((g i).sym == x) &&
      (g i).next.all (fun j => guard g j xs e)

def popAll (g : Graph) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | _::xs => (g i).next.flatMap (fun j => popAll g j xs)

theorem guard_pop (g : Graph) (pre : List Nat) (e : Bool)
    {i : Nat} {w : List Nat} (hs : Rep g i w) (hg : guard g i pre e = true) :
    ∃ j tail, w = pre ++ tail ∧ Rep g j tail ∧
      j ∈ popAll g i pre ∧ (e = true → tail = []) := by
  induction pre generalizing i w with
  | nil =>
    refine ⟨i,w,rfl,hs,by simp [popAll],?_⟩
    intro he
    have hz : (g i).sym = 0 := by simpa [guard,he] using hg
    cases hs with
    | nil => rfl
    | cons i j x xs hn hx hedge ht => exact False.elim (hn (hx.symm.trans hz))
  | cons x xs ih =>
    simp only [guard,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hg
    have hn : x ≠ 0 := hg.1.1
    have hx : (g i).sym = x := hg.1.2
    cases hs with
    | nil i hz => exact False.elim (hn (hx.symm.trans hz))
    | cons i j y ys hy hsy hedge ht =>
      have heq : y = x := hsy.symm.trans hx
      subst y
      have hh := List.all_eq_true.mp hg.2 j hedge
      obtain ⟨k,tail,hw,htail,hm,he⟩ := ih ht hh
      refine ⟨k,tail,by simp [hw,heq],htail,?_,he⟩
      exact List.mem_flatMap.mpr ⟨j,hedge,hm⟩

/-- A reverse-edge hint is checked against the actual forward graph. -/
def choose (g : Graph) (x i : Nat) : List Nat → Option Nat
  | [] => none
  | j::js => if (x != 0) && ((g j).sym == x) && (g j).next.contains i
      then some j else choose g x i js

theorem choose_sound (g : Graph) (x i : Nat) (candidates : List Nat) {j : Nat}
    (h : choose g x i candidates = some j) :
    x ≠ 0 ∧ (g j).sym = x ∧ i ∈ (g j).next := by
  induction candidates with
  | nil => simp [choose] at h
  | cons k ks ih =>
    simp only [choose] at h
    split at h
    next hc =>
      have he : k = j := Option.some.inj h
      subst j
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.contains_iff_mem] at hc
      exact ⟨hc.1.1,hc.1.2,hc.2⟩
    next => exact ih h

def push (g : Graph) : List Nat → Nat → Option Nat
  | [], i => some i
  | x::xs, i => (push g xs i).bind (fun j => choose g x j (g j).prev)

theorem push_sound (g : Graph) (pre : List Nat) {i j : Nat} {tail : List Nat}
    (hs : Rep g i tail) (h : push g pre i = some j) :
    Rep g j (pre ++ tail) := by
  induction pre generalizing i j with
  | nil =>
    have he : i = j := Option.some.inj h
    subst j
    exact hs
  | cons x xs ih =>
    simp only [push] at h
    cases e : push g xs i with
    | none => simp [e] at h
    | some k =>
      have hc : choose g x k (g k).prev = some j := by simpa [e] using h
      obtain ⟨hn,hx,he⟩ := choose_sound g x k (g k).prev hc
      exact Rep.cons j k x (xs++tail) hn hx he (ih hs e)

structure Rule where
  lp : List Nat
  rp : List Nat
  lo : List Nat
  ro : List Nat
  lend : Bool
  rend : Bool
  cost : Nat
  deriving Inhabited

/-- The rule is a literal ordinary execution for arbitrary untouched
bit tails, with exact finite blank boundaries where flagged. -/
def Rule.Valid (p : PartialMachine) (r : Rule) : Prop :=
  0 < r.cost ∧ ∀ l t : List Bool,
    (r.lend = true → l = []) → (r.rend = true → t = []) →
    run0 p r.cost ⟨0,decodeL r.lp ++ l,decodeR r.rp ++ t⟩ =
      some ⟨0,decodeL r.lo ++ l,decodeR r.ro ++ t⟩

structure Certified (p : PartialMachine) where
  rule : Rule
  valid : rule.Valid p

structure Data (p : PartialMachine) where
  left : Graph
  right : Graph
  nleft : Nat
  rows : Nat → List (Nat × Nat)
  rules : Nat → Certified p

def headRow {p : PartialMachine} (d : Data p) (i : Nat) : List (Nat × Nat) :=
  if i < d.nleft then d.rows i else []

def Inv {p : PartialMachine} (d : Data p) (l r : List Nat) : Prop :=
  ∃ i j rid, Rep d.left i l ∧ Rep d.right j r ∧ (j,rid) ∈ headRow d i

def checkPair {p : PartialMachine} (d : Data p) (i : Nat) (a : Nat × Nat) : Bool :=
  let (j,rid) := a
  let r := (d.rules rid).rule
  guard d.left i r.lp r.lend && guard d.right j r.rp r.rend &&
    (popAll d.left i r.lp).all (fun i0 =>
      match push d.left r.lo i0 with
      | none => false
      | some i1 => (popAll d.right j r.rp).all (fun j0 =>
        match push d.right r.ro j0 with
        | none => false
        | some j1 => (headRow d i1).any (fun b => b.1 == j1)))

def checkRow {p : PartialMachine} (d : Data p) (i : Nat) : Bool :=
  (headRow d i).all (checkPair d i)

def checkRange {p : PartialMachine} (d : Data p) (lo count : Nat) : Bool :=
  (List.range count).all (fun k => checkRow d (lo+k))

theorem checkRange_sound {p : PartialMachine} (d : Data p) {lo count i : Nat}
    (h : checkRange d lo count = true) (hlo : lo ≤ i) (hhi : i < lo+count) :
    checkRow d i = true := by
  have H := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(i-lo)=i by omega] using H

theorem progress {p : PartialMachine} (d : Data p)
    (hc : ∀ i, checkRow d i = true) (l r : List Nat) (hs : Inv d l r) :
    ∃ t l' r', 0 < t ∧ run0 p t (cfg l r) = some (cfg l' r') ∧ Inv d l' r' := by
  obtain ⟨i,j,rid,hl,hr,hm⟩ := hs
  let rule := (d.rules rid).rule
  have hv := (d.rules rid).valid
  have h := List.all_eq_true.mp (hc i) (j,rid) hm
  change (guard d.left i rule.lp rule.lend && guard d.right j rule.rp rule.rend &&
    (popAll d.left i rule.lp).all (fun i0 =>
      match push d.left rule.lo i0 with
      | none => false
      | some i1 => (popAll d.right j rule.rp).all (fun j0 =>
        match push d.right rule.ro j0 with
        | none => false
        | some j1 => (headRow d i1).any (fun b => b.1 == j1)))) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨i0,L,hL,hLs,hLi,hLe⟩ := guard_pop d.left rule.lp rule.lend hl h.1.1
  obtain ⟨j0,R,hR,hRs,hRi,hRe⟩ := guard_pop d.right rule.rp rule.rend hr h.1.2
  have hi := List.all_eq_true.mp h.2 i0 hLi
  cases ei : push d.left rule.lo i0 with
  | none => simp [ei] at hi
  | some i1 =>
    simp only [ei] at hi
    have hj := List.all_eq_true.mp hi j0 hRi
    cases ej : push d.right rule.ro j0 with
    | none => simp [ej] at hj
    | some j1 =>
      simp only [ej] at hj
      obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hj
      rcases a with ⟨j2,rid2⟩
      have hje : j2 = j1 := by simpa using he
      subst j2
      refine ⟨rule.cost,rule.lo++L,rule.ro++R,hv.1,?_,i1,j1,rid2,
        push_sound d.left rule.lo hLs ei,push_sound d.right rule.ro hRs ej,ha⟩
      rw [hL,hR]
      unfold cfg
      simp only [decodeL_append,decodeR_append]
      exact hv.2 (decodeL L) (decodeR R)
        (fun h => by rw [hLe h]; rfl) (fun h => by rw [hRe h]; rfl)

/-- Soundness of arbitrary-time graph closure; no finite horizon,
reachability search flag, or native evaluator is assumed. -/
theorem never_of_inv {p : PartialMachine} (d : Data p)
    (hc : ∀ i, checkRow d i = true) (entry : Nat) (l r : List Nat)
    (hentry : run0 p entry ⟨0,[],[]⟩ = some (cfg l r)) (hs : Inv d l r)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t L R, k ≤ t ∧
      run0 p t ⟨0,[],[]⟩ = some (cfg L R) ∧ Inv d L R := by
    intro k
    induction k with
    | zero => exact ⟨entry,l,r,by omega,hentry,hs⟩
    | succ k ih =>
      obtain ⟨t,L,R,ht,hr,hI⟩ := ih
      obtain ⟨u,L',R',hu,hstep,hI'⟩ := progress d hc L R hI
      exact ⟨t+u,L',R',by omega,join0 hr hstep,hI'⟩
  intro n
  obtain ⟨t,L,R,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some (cfg L R) :=
    (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

#print axioms guard_pop
#print axioms push_sound
#print axioms progress
#print axioms never_of_inv
end BB6.Agent48RunStack

import Lean

/-! Independent finite zipper semantics for the BB6 two-symbol model.
Partial tables distinguish absent slots (none) from assigned halts (some none).
The zipper includes the scanned cell at the head of l; omitted cells are zero. -/
namespace BB6.Agent26Independent
abbrev Slot := Fin 6 × Bool
structure Move where
  write : Bool
  right : Bool
  next : Fin 6
  deriving DecidableEq
abbrev Transition := Option Move
abbrev PartialMachine := Slot → Option Transition
abbrev Machine := Slot → Transition
def compatible (p : PartialMachine) (m : Machine) := ∀ s t, p s = some t → m s = t
def refine (p : PartialMachine) (s : Slot) (v : Transition) : PartialMachine :=
  fun x => if x = s then some v else p x

/-- Exactly F412's depth-five prefix, with arbitrary assigned F1 move.
    The index is retained for mechanical translation; every witness passes 5. -/
def fChild (_ : Fin 9) (v : Move) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,false,2⟩)
  | (2,false) => some (some ⟨true,true,5⟩)
  | (2,true) => some (some ⟨false,false,3⟩)
  | (3,false) => some (some ⟨false,true,4⟩)
  | (3,true) => some (some ⟨true,false,1⟩)
  | (4,false) => some (some ⟨true,true,2⟩)
  | (5,true) => some (some v)
  | _ => none

structure Z0 where
  q : Fin 6
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def move0 (mv : Move) (z : Z0) : Z0 :=
  if mv.right then
    ⟨mv.next,z.r.headD false::mv.write::z.l.tail,z.r.tail⟩
  else ⟨mv.next,z.l.tail,mv.write::z.r⟩

def step0 (p : PartialMachine) (z : Z0) : Option Z0 :=
  ((p (z.q,z.l.headD false)).bind id).map (fun mv => move0 mv z)

def run0 (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => (step0 p z).bind (run0 p n)

def full (m : Machine) : PartialMachine := fun s => some (m s)
def NeverHalts (m : Machine) : Prop := ∀ n, (run0 (full m) n ⟨0,[],[]⟩).isSome = true

theorem run0_add (p : PartialMachine) (n k : Nat) (z : Z0) :
    run0 p (n+k) z = (run0 p n z).bind (run0 p k) := by
  induction n generalizing z with
  | zero => simp [run0]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run0]
    cases step0 p z with
    | none => rfl
    | some t => exact ih t

theorem join0 {p : PartialMachine} {n k : Nat} {a b c : Z0}
    (h : run0 p n a = some b) (g : run0 p k b = some c) :
    run0 p (n+k) a = some c := by
  rw [run0_add,h]; exact g

def rep (P : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => P ++ rep P n

theorem rep_snoc (P : List Bool) (n : Nat) : rep P n ++ P = P ++ rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem sweepL (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, run0 p k ⟨q,lp++I++L,rp++R⟩ = some ⟨q,lp++L,rp++O++R⟩)
    (n : Nat) (L R : List Bool) :
    run0 p (k*n) ⟨q,lp++rep I n++L,rp++R⟩ = some ⟨q,lp++L,rp++rep O n++R⟩ := by
  induction n generalizing R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := one (rep I n++L) R
    have h2 := ih (O++R)
    have h1' : run0 p k ⟨q,lp++rep I (n+1)++L,rp++R⟩ =
        some ⟨q,lp++rep I n++L,rp++(O++R)⟩ := by
      simpa only [rep,List.append_assoc] using h1
    have H := join0 h1' h2
    rw [Nat.mul_succ, Nat.add_comm (k*n) k]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O R,rep_snoc O n] using H

theorem sweepR (p : PartialMachine) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, run0 p k ⟨q,lp++L,rp++I++R⟩ = some ⟨q,lp++O++L,rp++R⟩)
    (n : Nat) (L R : List Bool) :
    run0 p (k*n) ⟨q,lp++L,rp++rep I n++R⟩ = some ⟨q,lp++rep O n++L,rp++R⟩ := by
  induction n generalizing L with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := one L (rep I n++R)
    have h2 := ih (O++L)
    have h1' : run0 p k ⟨q,lp++L,rp++rep I (n+1)++R⟩ =
        some ⟨q,lp++(O++L),rp++rep I n++R⟩ := by
      simpa only [rep,List.append_assoc] using h1
    have H := join0 h1' h2
    rw [Nat.mul_succ, Nat.add_comm (k*n) k]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O L,rep_snoc O n] using H

theorem step_complete (p : PartialMachine) (m : Machine) (hm : compatible p m)
    (z d : Z0) (h : step0 p z = some d) : step0 (full m) z = some d := by
  unfold step0 at h ⊢
  cases ht : p (z.q,z.l.headD false) with
  | none => rw [ht] at h; contradiction
  | some t =>
    have ht' := hm _ _ ht
    simp only [full,ht',Option.bind_some]
    simpa only [ht,Option.bind_some] using h

theorem run_complete (p : PartialMachine) (m : Machine) (hm : compatible p m)
    (n : Nat) (z d : Z0) (h : run0 p n z = some d) : run0 (full m) n z = some d := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    simp only [run0] at h ⊢
    cases hs : step0 p z with
    | none => simp [hs] at h
    | some c =>
      have hc := step_complete p m hm z c hs
      rw [hc]
      exact ih c (by simpa only [hs,Option.bind_some] using h)

theorem never_of_growth (p : PartialMachine) (family : Nat → Z0)
    (entry : Nat) (cost : Nat → Nat)
    (first : run0 p entry ⟨0,[],[]⟩ = some (family 0))
    (positive : ∀ k, 0 < cost k)
    (growth : ∀ k, run0 p (cost k) (family k) = some (family (k+1)))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (family k) := by
    intro k
    induction k with
    | zero => exact ⟨entry,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      have hp := positive k
      exact ⟨t+cost k,by omega,join0 hr (growth k)⟩
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  have H := run_complete p m hm t ⟨0,[],[]⟩ (family n) hr
  rw [show t=n+(t-n) by omega,run0_add] at H
  cases he : run0 (full m) n ⟨0,[],[]⟩ with
  | none => simp [he] at H
  | some c => rfl

#print axioms never_of_growth
end BB6.Agent26Independent

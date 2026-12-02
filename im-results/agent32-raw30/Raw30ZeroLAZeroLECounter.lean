import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroLAZeroLECounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- Two variants differ only in F1. Both implement the same sweep on
    a growing alternating frame followed by a finite three-symbol digit word. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,0⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => if v then some (some ⟨true,false,5⟩) else some (some ⟨false,false,4⟩)
  | _,_ => none

def R4 : List Bool := [true,false,true,false]
def L4 : List Bool := [false,false,true,true]
def L3 : List Bool := [false,false,true]
def D0 : List Bool := [false,false,false]
def D1 : List Bool := [false,true,false]
def D2 : List Bool := [true,false,false]

inductive Digit where | z | o | t
def digits : List Digit → List Bool
  | [] => []
  | .z::ds => D0 ++ digits ds
  | .o::ds => D1 ++ digits ds
  | .t::ds => D2 ++ digits ds

def prependOnes : Nat → List Digit → List Digit
  | 0,ds => ds
  | k+1,ds => .o :: prependOnes k ds

theorem digits_prepend (k : Nat) (ds : List Digit) :
    digits (prependOnes k ds) = rep D1 k ++ digits ds := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prependOnes,digits,rep,ih,List.append_assoc]

def edge (n : Nat) (ds : List Digit) : Z0 :=
  ⟨0,[],rep R4 (n+1)++digits ds⟩

def scan (n k : Nat) (ds : List Digit) : Z0 :=
  ⟨0,false::(rep L3 k++rep L4 (n+1)),digits ds⟩

def back (n k : Nat) (R : List Bool) : Z0 :=
  ⟨0,(false::(rep L3 k++rep L4 n)).drop 2,true::true::R⟩

theorem right4Start (v : Bool) (R : List Bool) :
    run0 (table v) 8 ⟨0,[],R4++R⟩ =
      some ⟨0,false::L4,R⟩ := by cases v <;> rfl

theorem right4One (v : Bool) (L R : List Bool) :
    run0 (table v) 8 ⟨0,false::L,R4++R⟩ =
      some ⟨0,false::(L4++L),R⟩ := by cases v <;> rfl

theorem rightFrame (v : Bool) (n : Nat) (ds : List Digit) :
    run0 (table v) (8+8*n) (edge n ds) = some (scan n 0 ds) := by
  have h := right4Start v (rep R4 n++digits ds)
  have g := sweepR (table v) 0 [false] [] R4 L4 8
    (by intro L R; exact right4One v L R) n L4 (digits ds)
  have H := join0 h g
  simpa only [edge,scan,rep,List.nil_append,List.append_assoc,List.cons_append,
    rep_snoc L4 n] using H

theorem rightDigit (v : Bool) (n k : Nat) (ds : List Digit) :
    run0 (table v) 3 (scan n k (.t::ds)) = some (scan n (k+1) ds) := by
  cases v <;> rfl

theorem turnZero (v : Bool) (n k : Nat) (ds : List Digit) :
    run0 (table v) 10 (scan n k (.z::ds)) =
      some (back (n+1) k (digits (.t::ds))) := by
  cases k <;> cases v <;> rfl

theorem turnOne (v : Bool) (n k : Nat) (ds : List Digit) :
    run0 (table v) 6 (scan n k (.o::ds)) =
      some (back (n+1) k (digits (.z::ds))) := by
  cases k <;> cases v <;> rfl

theorem turnEmpty (v : Bool) (n k : Nat) :
    run0 (table v) 10 (scan n k []) =
      some (back (n+1) k (digits [.t])) := by
  cases k <;> cases v <;> rfl

theorem scanDigits (v : Bool) (n k : Nat) (ds : List Digit) :
    ∃ k' U t, run0 (table v) t (scan n k ds) =
      some (back (n+1) k' (digits U)) := by
  induction ds generalizing k with
  | nil => exact ⟨k,[.t],10,turnEmpty v n k⟩
  | cons d ds ih =>
    cases d with
    | z => exact ⟨k,.t::ds,10,turnZero v n k ds⟩
    | o => exact ⟨k,.z::ds,6,turnOne v n k ds⟩
    | t =>
      obtain ⟨k',U,t,ht⟩ := ih (k+1)
      exact ⟨k',U,3+t,join0 (rightDigit v n k ds) ht⟩

theorem back3 (v : Bool) (n k : Nat) (R : List Bool) :
    run0 (table v) (if v then 9 else 7) (back (n+1) (k+1) R) =
      some (back (n+1) k (D1++R)) := by
  cases k <;> cases v <;> rfl

theorem back4 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (if v then 10 else 8) (back (n+1) 0 R) =
      some (back n 0 (R4++R)) := by
  cases n <;> cases v <;> rfl

theorem back3All (v : Bool) (n k : Nat) (R : List Bool) :
    ∃ t, run0 (table v) t (back (n+1) k R) =
      some (back (n+1) 0 (rep D1 k++R)) := by
  induction k generalizing R with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (D1++R)
    have H := join0 (back3 v n k R) ht
    refine ⟨(if v then 9 else 7)+t,?_⟩
    rw [← List.append_assoc, rep_snoc] at H
    exact H

theorem back4All (v : Bool) (n : Nat) (R : List Bool) :
    ∃ t, run0 (table v) t (back n 0 R) =
      some (back 0 0 (rep R4 n++R)) := by
  induction n generalizing R with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (R4++R)
    have H := join0 (back4 v n R) ht
    refine ⟨(if v then 10 else 8)+t,?_⟩
    rw [← List.append_assoc, rep_snoc] at H
    exact H

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) (if v then 8 else 6) (back 0 0 R) =
      some ⟨0,[],R4++R⟩ := by cases v <;> rfl

theorem epoch (v : Bool) (n : Nat) (ds : List Digit) :
    ∃ ds' t, 0<t ∧ run0 (table v) t (edge n ds) = some (edge (n+1) ds') := by
  obtain ⟨k,U,t,ht⟩ := scanDigits v n 0 ds
  obtain ⟨a,ha⟩ := back3All v n k (digits U)
  obtain ⟨b,hb⟩ := back4All v (n+1) (rep D1 k++digits U)
  have H := join0 (join0 (join0 (join0 (rightFrame v n ds) ht) ha) hb)
    (finish v (rep R4 (n+1)++(rep D1 k++digits U)))
  refine ⟨prependOnes k U,8+8*n+t+a+b+(if v then 8 else 6),by omega,?_⟩
  simpa only [edge,digits_prepend,rep,List.append_assoc] using H

theorem first (v : Bool) :
    run0 (table v) (if v then 18 else 16) ⟨0,[],[]⟩ =
      some (edge 0 [.t]) := by cases v <;> rfl

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ ds t, k ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (edge k ds) := by
    intro k
    induction k with
    | zero => exact ⟨[.t],_,Nat.zero_le _,first v⟩
    | succ k ih =>
      obtain ⟨ds,t,ht,hr⟩ := ih
      obtain ⟨ds',a,hpos,ha⟩ := epoch v k ds
      exact ⟨ds',t+a,by omega,join0 hr ha⟩
  intro n
  obtain ⟨ds,t,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun (table v) t start).map project = some (edge n ds) :=
    (run_project (table v) t start).trans hr
  cases h : Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace V0
def table := BB6.Agent32Raw30ZeroLAZeroLECounter.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroLAZeroLECounter.never false m hm
end V0
namespace V1
def table := BB6.Agent32Raw30ZeroLAZeroLECounter.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroLAZeroLECounter.never true m hm
end V1
#print axioms V0.never
#print axioms V1.never
end BB6.Agent32Raw30ZeroLAZeroLECounter

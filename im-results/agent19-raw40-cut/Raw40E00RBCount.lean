import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E00RBCount
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (if v then ⟨true,true,3⟩ else ⟨false,false,4⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
abbrev U (n : Nat) := List.replicate n true
def D0 : List Bool := [true,true,true,true]
def D1 : List Bool := [false,true,true,true]
def D2 : List Bool := [true,false,true,true]
def D3 : List Bool := [false,false,true,true]
def L (k : Nat) : List Bool := U (4*k+3) ++ [false]
inductive Digits : List Bool → Prop where
  | nil : Digits []
  | d0 {R} : Digits R → Digits (D0++R)
  | d1 {R} : Digits R → Digits (D1++R)
  | d2 {R} : Digits R → Digits (D2++R)
  | d3 {R} : Digits R → Digits (D3++R)

theorem digitPrefix {R : List Bool} (h : Digits R) (k : Nat) : Digits (U (4*k) ++ R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change Digits (List.replicate (4*(k+1)) true ++ R)
    rw [show 4*(k+1)=4+4*k by omega, ← List.replicate_append_replicate, List.append_assoc]
    exact Digits.d0 ih

theorem leftStep (v : Bool) (l r : List Bool) :
  run0 (table v) 1 ⟨4,true::l,r⟩ = some ⟨4,l,true::r⟩ := by cases v <;> rfl

theorem leftSweep (v : Bool) (n : Nat) (R : List Bool) :
  run0 (table v) n ⟨4,U n++[false],R⟩ = some ⟨4,[false],U n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (leftStep v (U n++[false]) R) (ih (true::R))
    have hr : U (n+1) ++ R = U n ++ true::R := by
      change List.replicate (n+1) true ++ R = _
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [hr]
    have hn : U (n+1) ++ [false] = true::(U n++[false]) := by rfl
    rw [hn,show n+1=1+n by omega]
    exact H

def resetCost (v : Bool) := if v then 7 else 5
theorem reset (v : Bool) (R : List Bool) :
    run0 (table v) (resetCost v) ⟨4,[false],U 3++R⟩ = some ⟨5,L 0,R⟩ := by cases v <;> rfl

theorem home (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) ((4*k+3)+resetCost v) ⟨4,L k,R⟩ = some ⟨5,L 0,U (4*k)++R⟩ := by
  have h := leftSweep v (4*k+3) R
  have he : U (4*k+3) ++ R = U 3 ++ (U (4*k)++R) := by
    change List.replicate (4*k+3) true ++ R = List.replicate 3 true ++ (List.replicate (4*k) true ++ R)
    rw [Nat.add_comm (4*k) 3,← List.replicate_append_replicate,List.append_assoc]
  rw [he] at h
  exact join0 h (reset v (U (4*k)++R))

theorem first0 (v : Bool) (l r : List Bool) :
  run0 (table v) 2 ⟨5,true::l,D0++r⟩ = some ⟨4,true::l,D1++r⟩ := by cases v <;> rfl

theorem first2 (v : Bool) (l r : List Bool) :
  run0 (table v) 2 ⟨5,true::l,D2++r⟩ = some ⟨4,true::l,D3++r⟩ := by cases v <;> rfl

def oneCost (v : Bool) := if v then 5 else 3
theorem first1 (v : Bool) (l r : List Bool) :
  run0 (table v) (oneCost v) ⟨5,true::l,D1++r⟩ = some ⟨4,true::true::l,[false,true,true]++r⟩ := by cases v <;> rfl

theorem carry (v : Bool) (l r : List Bool) :
  run0 (table v) 4 ⟨5,true::l,D3++r⟩ = some ⟨5,U 5++l,r⟩ := by cases v <;> rfl

theorem overflow (v : Bool) (l : List Bool) :
  run0 (table v) 8 ⟨5,true::l,[]⟩ = some ⟨4,true::l,D1⟩ := by cases v <;> rfl

theorem entry (v : Bool) : run0 (table v) (if v then 40 else 36) ⟨0,[],[]⟩ = some ⟨5,L 0,D1⟩ := by cases v <;> rfl

theorem stepGood (v : Bool) (k : Nat) {R : List Bool} (h : Digits R) :
    ∃ t k' R', 0 < t ∧ Digits R' ∧
      run0 (table v) t ⟨5,L k,R⟩ = some ⟨5,L k',R'⟩ := by
  have hl : L k = true::(U (4*k+2)++[false]) := rfl
  cases h with
  | nil =>
    have h1 := overflow v (U (4*k+2)++[false])
    rw [← hl] at h1
    exact ⟨_,0,_,by omega,digitPrefix (Digits.d1 Digits.nil) k,join0 h1 (home v k D1)⟩
  | @d0 R h =>
    have h1 := first0 v (U (4*k+2)++[false]) R
    rw [← hl] at h1
    exact ⟨_,0,_,by omega,digitPrefix (Digits.d1 h) k,join0 h1 (home v k (D1++R))⟩
  | @d1 R h =>
    have h1 := first1 v (U (4*k+2)++[false]) R
    rw [← hl] at h1
    have h2 := leftStep v (L k) ([false,true,true]++R)
    have h3 := join0 h1 h2
    exact ⟨_,0,_,by omega,digitPrefix (Digits.d2 h) k,join0 h3 (home v k (D2++R))⟩
  | @d2 R h =>
    have h1 := first2 v (U (4*k+2)++[false]) R
    rw [← hl] at h1
    exact ⟨_,0,_,by omega,digitPrefix (Digits.d3 h) k,join0 h1 (home v k (D3++R))⟩
  | @d3 R h =>
    have h1 := carry v (U (4*k+2)++[false]) R
    rw [← hl] at h1
    have he : U 5 ++ (U (4*k+2)++[false]) = L (k+1) := by
      unfold L
      change List.replicate 5 true ++ (List.replicate (4*k+2) true ++ [false]) = _
      rw [← List.append_assoc,List.replicate_append_replicate]
      rw [show 5+(4*k+2)=4*(k+1)+3 by omega]
    rw [he] at h1
    exact ⟨4,k+1,R,by omega,h,h1⟩

theorem arbitrary (v : Bool) (n : Nat) : ∃ t k R, n ≤ t ∧ Digits R ∧
    run0 (table v) t ⟨0,[],[]⟩ = some ⟨5,L k,R⟩ := by
  induction n with
  | zero => exact ⟨_,0,D1,by omega,Digits.d1 Digits.nil,entry v⟩
  | succ n ih =>
    obtain ⟨t,k,R,ht,hR,hr⟩ := ih
    obtain ⟨u,k',R',hu,hR',hr'⟩ := stepGood v k hR
    exact ⟨t+u,k',R',by omega,hR',join0 hr hr'⟩

theorem neverVariant (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,R,ht,_,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some ⟨5,L k,R⟩ :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace M2603
def table := E00RBCount.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant false m hm
#print axioms never
end M2603
namespace M2607
def table := E00RBCount.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant true m hm
#print axioms never
end M2607
#print axioms arbitrary
end BB6.Agent19Raw40.E00RBCount

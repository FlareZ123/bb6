import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RF2912.M2912
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Raw40 A1=0LE/E0=0RF, canonical open ID 2912.
    F1 remains entirely unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true
abbrev V (n : Nat) := List.replicate n false
inductive Digit where | zero | one | two

def low : Digit → List Bool
  | .zero => [false,false]
  | .one => [true,true]
  | .two => [false,true]
def high (d : Digit) : List Bool := [false,false,false] ++ low d
def enc : List Digit → List Bool
  | [] => []
  | d::ds => high d ++ enc ds
def home (d : Digit) (xs : List Digit) : Z0 :=
  ⟨4,[false],[false,true]++low d++enc xs⟩
def scan (k : Nat) (R : List Bool) : Z0 := ⟨1,U (5*k+4)++[false],R⟩
def unwind (n : Nat) (R : List Bool) : Z0 := ⟨4,U n++[false],[false,true]++R⟩

theorem entry : run0 table 15 ⟨0,[],[]⟩ = some (home .two []) := by rfl

theorem lowZero (xs : List Digit) :
    run0 table 10 (home .zero xs) = some (home .one xs) := by rfl

theorem lowOne (xs : List Digit) :
    run0 table 8 (home .one xs) = some (home .two xs) := by rfl

theorem lowTwo (xs : List Digit) :
    run0 table 8 (home .two xs) = some (scan 0 (enc xs)) := by rfl

theorem carry (k : Nat) (R : List Bool) :
    run0 table 7 (scan k (high .two++R)) = some (scan (k+1) R) := by
  unfold scan
  rw [show 5*(k+1)+4=5*k+9 by omega]
  rfl

theorem stopZero (k : Nat) (R : List Bool) :
    run0 table 9 (scan k (high .zero++R)) = some (unwind (5*k+5) (low .one++R)) := by rfl

theorem stopOne (k : Nat) (R : List Bool) :
    run0 table 7 (scan k (high .one++R)) = some (unwind (5*k+5) (low .two++R)) := by rfl

theorem overflow (k : Nat) :
    run0 table 9 (scan k []) = some (unwind (5*k+5) (low .one)) := by rfl

theorem unwindStep (n : Nat) (R : List Bool) :
    run0 table 5 (unwind (n+1) R) = some (unwind n (false::R)) := by rfl

theorem unwindAll (n : Nat) (R : List Bool) :
    run0 table (5*n) (unwind n R) = some (unwind 0 (V n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (unwindStep n R) (ih (false::R))
    have hr : V (n+1)++R = V n++false::R := by
      change List.replicate (n+1) false ++ R = _
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [hr,show 5*(n+1)=5+5*n by omega]
    exact h

theorem encZeros (k : Nat) (xs : List Digit) :
    enc (List.replicate k .zero++xs) = V (5*k)++enc xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,enc,ih]
    change V 5 ++ (V (5*k) ++ enc xs) = _
    rw [← List.append_assoc,List.replicate_append_replicate]
    rw [show 5+5*k=5*(k+1) by omega]

theorem finish (k : Nat) (d : Digit) (xs : List Digit) :
    run0 table (5*(5*k+5)) (unwind (5*k+5) (low d++enc xs)) =
      some (home .zero (List.replicate k .zero++d::xs)) := by
  have h := unwindAll (5*k+5) (low d++enc xs)
  rw [h]
  unfold unwind home
  rw [encZeros]
  simp only [enc,high]
  change some (Z0.mk 4 [false] ([false,true] ++ (V (5*k+5)++(low d++enc xs)))) =
    some (Z0.mk 4 [false] (([false,true]++V 2)++(V (5*k)++((V 3++low d)++enc xs))))
  simp only [List.append_assoc]
  rw [← List.append_assoc (V (5*k)) (V 3) (low d++enc xs),List.replicate_append_replicate]
  rw [← List.append_assoc (V 2) (V (5*k+3)) (low d++enc xs),List.replicate_append_replicate]
  rw [show 2+(5*k+3)=5*k+5 by omega]

theorem resume (xs : List Digit) (k : Nat) :
    ∃ t ys, 0 < t ∧ run0 table t (scan k (enc xs)) = some (home .zero ys) := by
  induction xs generalizing k with
  | nil =>
    have h := join0 (overflow k) (finish k .one [])
    exact ⟨9+5*(5*k+5),List.replicate k Digit.zero++[Digit.one],by omega,h⟩
  | cons d xs ih =>
    cases d with
    | zero =>
      exact ⟨9+5*(5*k+5),_,by omega,join0 (stopZero k (enc xs)) (finish k .one xs)⟩
    | one =>
      exact ⟨7+5*(5*k+5),_,by omega,join0 (stopOne k (enc xs)) (finish k .two xs)⟩
    | two =>
      obtain ⟨t,ys,ht,hr⟩ := ih (k+1)
      exact ⟨7+t,ys,by omega,join0 (carry k (enc xs)) hr⟩

theorem advance (d : Digit) (xs : List Digit) :
    ∃ t e ys, 0<t ∧ run0 table t (home d xs) = some (home e ys) := by
  cases d with
  | zero => exact ⟨10,.one,xs,by decide,lowZero xs⟩
  | one => exact ⟨8,.two,xs,by decide,lowOne xs⟩
  | two =>
    obtain ⟨t,ys,ht,hr⟩ := resume xs 0
    exact ⟨8+t,.zero,ys,by omega,join0 (lowTwo xs) hr⟩

theorem arbitrary (n : Nat) : ∃ t d xs, n ≤ t ∧
    run0 table t ⟨0,[],[]⟩ = some (home d xs) := by
  induction n with
  | zero => exact ⟨15,.two,[],by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,d,xs,ht,hr⟩ := ih
    obtain ⟨u,e,ys,hu,hs⟩ := advance d xs
    exact ⟨t+u,e,ys,by omega,join0 hr hs⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,d,xs,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (home d xs) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms arbitrary
#print axioms never
end BB6.Agent19Raw40.E0RF2912.M2912

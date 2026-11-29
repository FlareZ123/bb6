import F412Partition
import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Unary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

inductive Variant where
  | zeroLB | zeroLE | oneLB | oneLE | oneRB
  deriving DecidableEq

def f1 : Variant → Move
  | .zeroLB => ⟨false,false,1⟩
  | .zeroLE => ⟨false,false,4⟩
  | .oneLB => ⟨true,false,1⟩
  | .oneLE => ⟨true,false,4⟩
  | .oneRB => ⟨true,true,1⟩

def p (v : Variant) : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) (f1 v)) (0,true) (some ⟨true,true,4⟩))
    (1,true) (some ⟨true,false,3⟩)) (4,true) (some ⟨true,true,0⟩)

def U (n : Nat) : List Bool := List.replicate n true

theorem u_add (m n : Nat) : U m ++ U n = U (m+n) := List.replicate_append_replicate

theorem u_pair (n : Nat) : rep [true,true] n = U (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2+2*n by omega,← u_add]
    rfl

def C (n : Nat) : Z0 := ⟨1,[false] ++ U (2*n+4) ++ [false],[]⟩
def tail (v : Variant) : List Bool := if v = .oneLE then [] else [false]
def turnCost : Variant → Nat
  | .zeroLB => 10
  | .zeroLE => 8
  | .oneLB => 4
  | .oneLE => 2
  | .oneRB => 6

def entryTime : Variant → Nat
  | .zeroLB => 60
  | .zeroLE => 56
  | .oneLB => 48
  | .oneLE => 44
  | .oneRB => 52

theorem entry (v : Variant) : run0 (p v) (entryTime v) ⟨0,[],[]⟩ = some (C 2) := by
  cases v <;> decide

theorem left2 (v : Variant) (L R : List Bool) :
    run0 (p v) 2 ⟨3,[true,true]++L,R⟩ = some ⟨3,L,[true,true]++R⟩ := by
  cases v <;> rfl

theorem right2 (v : Variant) (L R : List Bool) :
    run0 (p v) 2 ⟨0,[true]++L,[true,true]++R⟩ = some ⟨0,[true,true,true]++L,R⟩ := by
  cases v <;> rfl

theorem leftSweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (p v) (2*k) ⟨3,U (2*k)++L,R⟩ = some ⟨3,L,U (2*k)++R⟩ := by
  have h := sweepL (p v) 3 [] [] [true,true] [true,true] 2 (by
    intro L R; simpa only [List.nil_append] using left2 v L R) k L R
  simpa only [List.nil_append,u_pair] using h

theorem rightSweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (p v) (2*k) ⟨0,[true]++L,U (2*k)++R⟩ = some ⟨0,[true]++U (2*k)++L,R⟩ := by
  have h := sweepR (p v) 0 [true] [] [true,true] [true,true] 2 (by
    intro L R; simpa only [List.nil_append,List.cons_append] using right2 v L R) k L R
  simpa only [List.nil_append,u_pair] using h

theorem h1 (v : Variant) (n : Nat) : run0 (p v) 2 (C n) =
    some ⟨3,U (2*n+3)++[false],[false,true]⟩ := by cases v <;> rfl

theorem h2 (v : Variant) (n : Nat) :
    run0 (p v) (2*(n+1)) ⟨3,U (2*n+3)++[false],[false,true]⟩ =
    some ⟨3,[true,false],U (2*n+2)++[false,true]⟩ := by
  have h := leftSweep v (n+1) [true,false] [false,true]
  have he : 2*(n+1) = 2*n+2 := by omega
  have he' : U (2*(n+1)) ++ [true,false] = U (2*n+3) ++ [false] := by
    change U (2*(n+1)) ++ (U 1 ++ [false]) = _
    rw [← List.append_assoc,u_add]
    congr 1 <;> omega
  rw [he'] at h
  simpa only [he] using h

theorem h3 (v : Variant) (n : Nat) :
    run0 (p v) 3 ⟨3,[true,false],U (2*n+2)++[false,true]⟩ =
    some ⟨5,[true,true],U (2*n+3)++[false,true]⟩ := by cases v <;> rfl

theorem h4 (v : Variant) (n : Nat) :
    run0 (p v) (turnCost v) ⟨5,[true,true],U (2*n+3)++[false,true]⟩ =
    some ⟨0,[true,true]++tail v,U (2*n+3)++[false,true]⟩ := by cases v <;> rfl

theorem h5 (v : Variant) (n : Nat) :
    run0 (p v) (2*(n+1)) ⟨0,[true,true]++tail v,U (2*n+3)++[false,true]⟩ =
    some ⟨0,U (2*n+4)++tail v,[true,false,true]⟩ := by
  have h := rightSweep v (n+1) ([true]++tail v) [true,false,true]
  have he : U (2*(n+1)) ++ [true,false,true] = U (2*n+3) ++ [false,true] := by
    change U (2*(n+1)) ++ (U 1 ++ [false,true]) = _
    rw [← List.append_assoc,u_add]; congr 1 <;> omega
  have hl : [true] ++ U (2*(n+1)) ++ ([true]++tail v) = U (2*n+4) ++ tail v := by
    change U 1 ++ U (2*(n+1)) ++ (U 1 ++ tail v) = _
    rw [u_add,← List.append_assoc,u_add,show 1+2*(n+1)+1=2*n+4 by omega]
  rw [he,hl] at h
  exact h

theorem h6 (v : Variant) (n : Nat) :
    run0 (p v) 3 ⟨0,U (2*n+4)++tail v,[true,false,true]⟩ =
    some ⟨1,U (2*n+7)++tail v,[]⟩ := by cases v <;> rfl

theorem h7 (v : Variant) (n : Nat) :
    run0 (p v) 1 ⟨1,U (2*n+7)++tail v,[]⟩ =
    some ⟨3,U (2*n+6)++tail v,[true]⟩ := by cases v <;> rfl

theorem h8 (v : Variant) (n : Nat) :
    run0 (p v) (2*(n+3)) ⟨3,U (2*n+6)++tail v,[true]⟩ =
    some ⟨3,tail v,U (2*n+7)⟩ := by
  have h := leftSweep v (n+3) (tail v) [true]
  have he : U (2*(n+3)) ++ [true] = U (2*n+7) := by
    change U (2*(n+3)) ++ U 1 = _
    rw [u_add]; congr 1 <;> omega
  rw [he,show 2*(n+3)=2*n+6 by omega] at h
  simpa only [show 2*(n+3)=2*n+6 by omega] using h

theorem h9 (v : Variant) (n : Nat) :
    run0 (p v) 2 ⟨3,tail v,U (2*n+7)⟩ =
    some ⟨0,[true,true,false],U (2*n+5)⟩ := by cases v <;> rfl

theorem h10 (v : Variant) (n : Nat) :
    run0 (p v) (2*(n+2)) ⟨0,[true,true,false],U (2*n+5)⟩ =
    some ⟨0,U (2*n+6)++[false],[true]⟩ := by
  have h := rightSweep v (n+2) [true,false] [true]
  have he : U (2*(n+2)) ++ [true] = U (2*n+5) := by
    change U (2*(n+2)) ++ U 1 = _
    rw [u_add]; congr 1 <;> omega
  have hl : [true] ++ U (2*(n+2)) ++ [true,false] = U (2*n+6) ++ [false] := by
    change U 1 ++ U (2*(n+2)) ++ (U 1 ++ [false]) = _
    rw [u_add,← List.append_assoc,u_add,show 1+2*(n+2)+1=2*n+6 by omega]
  rw [he,hl] at h
  exact h

theorem h11 (v : Variant) (n : Nat) :
    run0 (p v) 3 ⟨0,U (2*n+6)++[false],[true]⟩ = some (C (n+2)) := by
  have he : 2*(n+2)+4 = 2*n+8 := by omega
  cases v <;> simp only [C,he] <;> rfl

theorem growth (v : Variant) (n : Nat) :
    run0 (p v) (8*n+28+turnCost v) (C n) = some (C (n+2)) := by
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0
    (h1 v n) (h2 v n)) (h3 v n)) (h4 v n)) (h5 v n)) (h6 v n)) (h7 v n)) (h8 v n)) (h9 v n)) (h10 v n)) (h11 v n)
  have he : 2+2*(n+1)+3+turnCost v+2*(n+1)+3+1+2*(n+3)+2+2*(n+2)+3 = 8*n+28+turnCost v := by omega
  rw [← he]
  exact h

theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) :
    NeverHalts m := by
  apply never_of_growth (p v) (fun n => C (2*n+2)) (entryTime v)
    (fun n => 8*(2*n+2)+28+turnCost v) (entry v) _ _ m hm
  · intro n
    omega
  · intro n
    rw [show 2*(n+1)+2 = 2*n+2+2 by omega]
    exact growth v (2*n+2)

theorem cover (v : Variant) (B : Nat) (m : Machine)
    (hm : compatible (p v) m) : WeightedBound B m :=
  weighted_never B m (never v m hm)

#print axioms entry
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent26F412F1Unary

import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC495357
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 10000
set_option maxHeartbeats 0

inductive Variant | v49 | v53 | v57

def table (v : Variant) : PartialMachine := FAR.fromCodes [7,2,11,21,13,0,17,19,10,15,24,match v with | .v49 => 10 | .v53 => 12 | .v57 => 19]
def p : Variant → Nat | .v49 => 5 | .v53 => 7 | .v57 => 3
def entry : Variant → Nat | .v49 => 220 | .v53 => 246 | .v57 => 194
def O (n : Nat) : List Bool := List.replicate n true

theorem O_add (n m : Nat) : O (n+m) = O n ++ O m := by
  induction n with
  | zero => simp [O]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [O, List.replicate_succ, List.cons_append] at *
    exact congrArg (true :: ·) ih

theorem startPhase (v : Variant) (L R : List Bool) :
    run0 (table v) (p v) ⟨0,false::L,[true,true,true]++R⟩ = some ⟨4,[true,true,false,true]++L,R⟩ := by cases v <;> rfl

theorem pair (v : Variant) (L R : List Bool) :
    run0 (table v) 2 ⟨4,true::L,[true,true]++R⟩ = some ⟨4,[true,true,true]++L,R⟩ := by cases v <;> rfl

theorem right_sweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) (2*k) ⟨4,true::L,O (2*k)++R⟩ = some ⟨4,true::(O (2*k)++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (pair v L (O (2*k)++R)) (ih (true::true::L))
    rw [show 2*(k+1)=2+2*k by omega, O_add]
    have e : O (2*k) ++ [true,true] = O 2 ++ O (2*k) := by
      change O (2*k) ++ O 2 = O 2 ++ O (2*k)
      rw [← O_add, ← O_add, Nat.add_comm]
    have he : O (2*k) ++ true::true::L = (O 2 ++ O (2*k)) ++ L := by
      rw [← e,List.append_assoc]; rfl
    rw [he] at h
    simpa only [show O 2=[true,true] by rfl,List.append_assoc] using h

theorem turn (v : Variant) (L : List Bool) :
    run0 (table v) 15 ⟨4,true::true::L,[false,true]⟩ = some ⟨0,false::true::true::L,[true,true,true,false]⟩ := by cases v <;> rfl

theorem phase1 (v : Variant) (L : List Bool) :
    run0 (table v) (p v+14) ⟨0,false::L,[true,true,true,false]⟩ = some ⟨0,false::true::L,[true,true,true,true,false]⟩ := by cases v <;> rfl

theorem phase2 (v : Variant) (L : List Bool) :
    run0 (table v) (p v+6) ⟨0,false::L,[true,true,true,true,false]⟩ = some ⟨0,false::true::L,[true,true,false,true]⟩ := by cases v <;> rfl

theorem phase3 (v : Variant) (L : List Bool) :
    run0 (table v) (p v+5) ⟨0,false::L,[true,true,false,true]⟩ = some ⟨0,true::true::true::L,[false,true]⟩ := by cases v <;> rfl

theorem left_one (v : Variant) (L R : List Bool) :
    run0 (table v) 1 ⟨0,true::L,R⟩ = some ⟨0,L,true::R⟩ := by cases v <;> rfl

theorem left_sweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) k ⟨0,O k++L,R⟩ = some ⟨0,L,O k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (left_one v (O k++L) R) (ih (true::R))
    rw [show k+1=1+k by omega,O_add]
    have he : O k ++ true::R = (O 1 ++ O k) ++ R := by
      rw [show true::R = O 1 ++ R by rfl,← List.append_assoc,← O_add,Nat.add_comm k 1,O_add]
    rw [he] at h
    simpa only [show O 1=[true] by rfl,List.append_assoc,List.cons_append,List.nil_append] using h

/-- Uniform return; L is completely arbitrary. The F0 hole is never queried. -/
theorem returnStep (v : Variant) (k : Nat) (L : List Bool) :
    run0 (table v) (4*p v+4*k+47) ⟨0,false::L,O (2*k+3)++[false,true]⟩ =
      some ⟨0,false::true::L,O (2*k+7)++[false,true]⟩ := by
  have h1 := startPhase v L (O (2*k)++[false,true])
  have h2 := right_sweep v k (true::false::true::L) [false,true]
  have h12 := join0 h1 h2
  have he : true::(O (2*k) ++ true::false::true::L) = true::true::(O (2*k) ++ false::true::L) := by
    have H : O (2*k)++[true] = [true]++O (2*k) := by
      change O (2*k)++O 1 = O 1++O (2*k)
      rw [← O_add,← O_add,Nat.add_comm]
    change true::(O (2*k) ++ ([true] ++ false::true::L)) = true::([true] ++ (O (2*k) ++ false::true::L))
    rw [← List.append_assoc,H,List.append_assoc]
  rw [he] at h12
  have h3 := turn v (O (2*k)++false::true::L)
  have h4 := phase1 v (true::true::(O (2*k)++false::true::L))
  have h5 := phase2 v (true::true::true::(O (2*k)++false::true::L))
  have h6 := phase3 v (true::true::true::true::(O (2*k)++false::true::L))
  have h := join0 (join0 (join0 (join0 h12 h3) h4) h5) h6
  have hL : true::true::true::true::true::true::true::(O (2*k)++false::true::L) = O (2*k+7) ++ false::true::L := by
    rw [show 2*k+7=7+2*k by omega,O_add,List.append_assoc]; rfl
  rw [hL] at h
  have H := join0 h (left_sweep v (2*k+7) (false::true::L) [false,true])
  have hR : [true,true,true] ++ (O (2*k)++[false,true]) = O (2*k+3)++[false,true] := by
    rw [show 2*k+3=3+2*k by omega,O_add,List.append_assoc]; rfl
  rw [hR,show p v+2*k+15+(p v+14)+(p v+6)+(p v+5)+(2*k+7)=4*p v+4*k+47 by omega] at H
  exact H

def family (n : Nat) : Z0 := ⟨0,false::(O (5+n)++[false,true]),O (7+4*n)++[false,true]⟩
def cost (v : Variant) (n : Nat) : Nat := 4*p v+55+8*n

theorem first (v : Variant) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (family 0) := by cases v <;> rfl
theorem growth (v : Variant) (n : Nat) : run0 (table v) (cost v n) (family n) = some (family (n+1)) := by
  have h := returnStep v (2+2*n) (O (5+n)++[false,true])
  rw [show 2*(2+2*n)+3=7+4*n by omega,show 2*(2+2*n)+7=7+4*(n+1) by omega,
      show 4*p v+4*(2+2*n)+47=cost v n by unfold cost; omega] at h
  have e : true::(O (5+n)++[false,true])=O (5+(n+1))++[false,true] := by
    change O 1 ++ (O (5+n)++[false,true]) = O (5+(n+1))++[false,true]
    rw [← List.append_assoc,← O_add,show 1+(5+n)=5+(n+1) by omega]
  rw [e] at h
  exact h

theorem cover (v : Variant) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth (table v) family (entry v) (cost v) (first v) (by intro n; unfold cost; omega) (growth v) m hm)

theorem cover49 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,2,11,21,13,0,17,19,10,15,24,10]) := cover .v49 B
theorem cover53 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,2,11,21,13,0,17,19,10,15,24,12]) := cover .v53 B
theorem cover57 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,2,11,21,13,0,17,19,10,15,24,19]) := cover .v57 B

#print axioms first
#print axioms returnStep
#print axioms growth
#print axioms cover49
#print axioms cover53
#print axioms cover57
end BB6.Agent2Raw132LC495357

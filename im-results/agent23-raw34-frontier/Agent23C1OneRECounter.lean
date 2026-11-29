import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRE.Counter

def p : PartialMachine := table [21,9,22,0,11,24,16,23,8,7,18,7]
def P : List Bool := [true,true,true,false]
def Z : List Bool := [false,false,true,false]
def O : List Bool := [false,true,false,false]
def T : List Bool := [false,false,false,true]
def gate (n : Nat) (R : List Bool) : Z0 := ⟨0,[false,false]++rep P n++[true,true,false,false],R⟩

theorem enterZero (n : Nat) (R : List Bool) :
    run0 p 12 (gate n (Z++R)) = some ⟨4,rep P n++[true,true,false,false],[true,false,false,true,false,false]++R⟩ := by rfl

theorem enterBlank (n : Nat) :
    run0 p 14 (gate n []) = some ⟨4,rep P n++[true,true,false,false],[true,false,false,true,false,false]⟩ := by rfl

theorem sweep (n : Nat) (R : List Bool) :
    run0 p (4*n) ⟨4,rep P n++[true,true,false,false],[true,false,false,true,false,false]++R⟩ =
      some ⟨4,[true,true,false,false],[true]++rep T n++[false,false,true,false,false]++R⟩ := by
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using
    sweepL p 4 [] [true] P T 4 (by intro L R; rfl) n [true,true,false,false] ([false,false,true,false,false]++R)

theorem rotate (n : Nat) : [false,false,true]++rep T n = rep Z n++[false,false,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep]
    rw [← List.append_assoc,show [false,false,true]++T = Z++[false,false,true] by rfl,List.append_assoc,ih,← List.append_assoc]

theorem leave (n : Nat) (R : List Bool) :
    run0 p 4 ⟨4,[true,true,false,false],[true]++rep T n++[false,false,true,false,false]++R⟩ =
      some ⟨0,[true,false],Z++rep Z n++O++R⟩ := by
  have h : run0 p 4 ⟨4,[true,true,false,false],[true]++rep T n++[false,false,true,false,false]++R⟩ =
      some ⟨0,[true,false],[false,false,true]++rep T n++[false,false,true,false,false]++R⟩ := by rfl
  rw [rotate] at h
  have e : rep Z n ++ [false,false,true] ++ [false,false,true,false,false] ++ R = Z ++ rep Z n ++ O ++ R := by
    simp only [List.append_assoc]
    change rep Z n ++ (Z++(O++R)) = Z++(rep Z n++(O++R))
    rw [← List.append_assoc,rep_snoc,List.append_assoc]
  rw [e] at h
  exact h

theorem finish (R : List Bool) : run0 p 16 ⟨0,[true,false],Z++R⟩ = some (gate 0 R) := by rfl

theorem carry (n : Nat) (R : List Bool) :
    run0 p (4*n+32) (gate n (Z++R)) = some (gate 0 (rep Z n++O++R)) := by
  have h := join0 (join0 (join0 (enterZero n R) (sweep n R)) (leave n R)) (finish (rep Z n++O++R))
  simpa only [List.append_assoc,show 12+4*n+4+16=4*n+32 by omega] using h

theorem blankCarry (n : Nat) :
    run0 p (4*n+34) (gate n []) = some (gate 0 (rep Z n++O)) := by
  have h1 := enterBlank n
  have h2 := sweep n []
  simp only [List.append_nil] at h2
  have h := join0 h1 h2
  have h3 := leave n []
  simp only [List.append_nil] at h3
  have h := join0 (join0 h h3) (finish (rep Z n++O))
  simpa only [List.append_assoc,show 14+4*n+4+16=4*n+34 by omega] using h

theorem one (n : Nat) (R : List Bool) : run0 p 4 (gate n (O++R)) = some (gate (n+1) R) := by rfl

def drainCost : Nat → Nat
  | 0 => 0
  | n+1 => drainCost n + (4*n+32) + drainCost n + 4

theorem drain (n : Nat) (R : List Bool) :
    run0 p (drainCost n) (gate 0 (rep Z n++R)) = some (gate n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++R)
    have h2 := carry n R
    rw [List.append_assoc] at h2
    have h3 := ih (O++R)
    have h4 := one n R
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by
      rw [← List.append_assoc,rep_snoc]; rfl
    rw [e]
    have H := join0 (join0 h1 h2) (join0 h3 h4)
    simpa only [List.append_assoc,drainCost,Nat.add_assoc] using H

def period (n : Nat) := 4*n+34+drainCost n+4

theorem growth (n : Nat) : run0 p (period n) (gate n []) = some (gate (n+1) []) := by
  have h1 := blankCarry n
  have h2 := drain n O
  have h3 := one n []
  rw [List.append_nil] at h3
  exact join0 (join0 h1 h2) h3

theorem first : run0 p 69 ⟨0,[],[]⟩ = some (gate 1 []) := by rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => gate (n+1) []) 69 (fun n => period (n+1)) first
    (by intro n; unfold period; omega)
    (by intro n; exact growth (n+1)) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent23C1OneRE.Counter

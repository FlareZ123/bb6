import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Counter16937

def p : PartialMachine := table [21,2,22,0,11,6,16,23,24,19,8,7]
abbrev oo (n : Nat) := rep [true,true] n
abbrev zz (n : Nat) := rep [false,false] n

def A (k : Nat) (x : Bool) (R : List Bool) : Z0 :=
  ⟨0,false::(oo k++[false]),false::false::x::R⟩
def F (k : Nat) (R : List Bool) : Z0 :=
  ⟨5,oo (k+2)++[false],true::R⟩
def gate (n : Nat) : Z0 := F (n+2) []

theorem sweepF (k : Nat) (R : List Bool) :
    run0 p (2*(k+2)+1) (F k R) = some (A 0 false (zz k++true::R)) := by
  have h1 := sweepL p 5 [] [] [true,true] [false,false] 2
    (by intro L R; rfl) (k+2) [false] (true::R)
  simp only [List.nil_append] at h1
  have h2 : run0 p 1 ⟨5,[false],zz (k+2)++true::R⟩ = some (A 0 false (zz k++true::R)) := by rfl
  exact join0 h1 h2

def zeroCost (x : Bool) (k : Nat) : Nat := (if x then 9 else 11)+(2*(k+2)+1)
def oneCost (x : Bool) : Nat := if x then 10 else 12

theorem zeroToF (k : Nat) (x : Bool) (R : List Bool) :
    run0 p (if x then 9 else 11) (A k x (false::R)) = some (F k R) := by
  cases x <;> rfl

theorem zeroDigit (k : Nat) (x : Bool) (R : List Bool) :
    run0 p (zeroCost x k) (A k x (false::false::R)) =
      some (A 0 false (zz k++true::false::R)) :=
  join0 (zeroToF k x (false::R)) (sweepF k (false::R))

theorem oneDigit (k : Nat) (x : Bool) (R : List Bool) :
    run0 p (oneCost x) (A k x (true::false::R)) = some (A (k+1) true R) := by
  cases x <;> rfl

theorem lastOne (k : Nat) : run0 p 10 (A k true [true]) = some (A (k+1) true []) := by rfl

theorem lastZero (k : Nat) : run0 p 9 (A k true []) = some (F k []) := by rfl

def drainCost : Nat → Nat
  | 0 => 28
  | n+1 => 2*drainCost n+2*(n+1)+24

theorem drain (n : Nat) (R : List Bool) :
    run0 p (drainCost n) (A 0 false (zz (n+1)++R)) = some (A (n+1) true R) := by
  induction n generalizing R with
  | zero => exact join0 (zeroDigit 0 false R) (oneDigit 0 false R)
  | succ n ih =>
    have h1 := ih (false::false::R)
    have h2 := zeroDigit (n+1) true R
    have h3 := ih (true::false::R)
    have h4 := oneDigit (n+1) true R
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have he : zz (n+2)++R = zz (n+1)++false::false::R := by
      rw [show zz (n+2)= [false,false]++zz (n+1) by rfl,← rep_snoc [false,false] (n+1),List.append_assoc]
      rfl
    rw [← he] at H
    unfold drainCost
    unfold zeroCost oneCost at H
    change run0 p (drainCost n+(9+(2*(n+1+2)+1))+drainCost n+10) (A 0 false (zz (n+2)++R)) = some (A (n+2) true R) at H
    rw [show drainCost n+(9+(2*(n+1+2)+1))+drainCost n+10=2*drainCost n+2*(n+1)+24 by omega] at H
    exact H

def period (n : Nat) : Nat := 2*(n+4)+1+drainCost (n+1)+19

theorem growth (n : Nat) : run0 p (period n) (gate n) = some (gate (n+1)) := by
  have h1 := sweepF (n+2) []
  have h2 := drain (n+1) [true]
  have h3 := lastOne (n+2)
  have h4 := lastZero (n+3)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  unfold period gate
  rw [show 2*(n+2+2)+1+drainCost (n+1)+10+9=2*(n+4)+1+drainCost (n+1)+19 by omega] at H
  exact H

theorem period_succ (n : Nat) : period (n+1) = 2*period n+2 := by
  unfold period
  rw [drainCost]
  omega

theorem period_formula (n : Nat) : period n+2 = 112*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [period_succ,Nat.pow_succ]; omega

theorem first : run0 p 91 ⟨0,[],[]⟩ = some (gate 0) := by rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p gate 91 period first
    (by intro n; unfold period; omega) growth m hm

#print axioms first
#print axioms growth
#print axioms period_formula
#print axioms never
end BB6.Agent23C1ZeroLE.Counter16937

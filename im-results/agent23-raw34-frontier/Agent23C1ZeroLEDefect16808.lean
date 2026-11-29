import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Defect16808

def p : PartialMachine := table [21,19,22,24,11,6,16,23,24,14,0,3]
abbrev ones (n : Nat) : List Bool := rep [true] n
theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl

def mid (j a : Nat) : Z0 := ⟨3,false::(ones (2*j+2)++false::ones (a+1)),ones a⟩
def gate (n : Nat) : Z0 := mid (n+2) 0

theorem sweepA (n : Nat) (L R : List Bool) :
    run0 p (5*n) ⟨0,true::true::(ones n++L),R⟩ =
      some ⟨0,true::true::L,ones n++R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    sweepL p 0 [true,true] [] [true] [true] 5 (by intro L R; rfl) n L R

theorem sweepD (n : Nat) (L R : List Bool) :
    run0 p n ⟨3,true::L,ones n++R⟩ = some ⟨3,true::(ones n++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem enter (j a : Nat) : run0 p 3 (mid (j+1) a) =
    some ⟨0,true::true::(ones (2*j)++false::ones (a+1)), true::false::ones (a+1)⟩ := by
  unfold mid
  rw [show 2*(j+1)+2=2*j+1+1+1+1 by omega]
  simp only [ones_succ,List.cons_append]
  rfl

theorem reduce (j a : Nat) : run0 p (12*j+9) (mid (j+1) a) = some (mid j (a+1)) := by
  have h1 := enter j a
  have h2 := sweepA (2*j) (false::ones (a+1)) (true::false::ones (a+1))
  rw [show true::false::ones (a+1) = ones 1++false::ones (a+1) by rfl,← List.append_assoc,← ones_add] at h2
  have h3 (L R : List Bool) : run0 p 4 ⟨0,true::true::false::L,R⟩ = some ⟨3,true::false::true::L,R⟩ := by rfl
  have H := join0 (join0 h1 h2) (h3 (ones (a+1)) (ones (2*j+1)++false::ones (a+1)))
  have h4 := sweepD (2*j+1) (false::true::ones (a+1)) (false::ones (a+1))
  have H := join0 H h4
  have h5 (L R : List Bool) : run0 p 1 ⟨3,true::L,false::R⟩ = some ⟨3,false::true::L,R⟩ := by rfl
  have H := join0 H (h5 (ones (2*j+1)++false::true::ones (a+1)) (ones (a+1)))
  rw [show 3+5*(2*j)+4+(2*j+1)+1=12*j+9 by omega] at H
  unfold mid
  rw [show 2*j+2=2*j+1+1 by omega,ones_succ,ones_succ (a+1),List.cons_append]
  exact H

def drainCost : Nat → Nat
  | 0 => 0
  | j+1 => 12*j+9+drainCost j

theorem drain (j a : Nat) : run0 p (drainCost j) (mid j a) = some (mid 0 (a+j)) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    have H := join0 (reduce j a) (ih (a+1))
    simpa only [drainCost,show a+1+j=a+(j+1) by omega] using H

theorem finishEnter (a : Nat) : run0 p 7 (mid 0 a) = some ⟨0,true::true::ones (a+2),ones (a+1)⟩ := by
  unfold mid
  rw [show a+2=a+1+1 by omega]
  simp only [ones_succ,List.cons_append]
  rfl

theorem finish (a : Nat) : run0 p (7*a+25) (mid 0 a) = some (mid (a+1) 0) := by
  have h1 := finishEnter a
  have h2 := sweepA (a+2) [] (ones (a+1))
  rw [List.append_nil,← ones_add,show a+2+(a+1)=2*a+3 by omega] at h2
  have h3 (R : List Bool) : run0 p 4 ⟨0,[true,true],R⟩ = some ⟨3,[true,false,true],R⟩ := by rfl
  have h4 := sweepD (2*a+3) [false,true] []
  rw [List.append_nil] at h4
  have h5 (L : List Bool) : run0 p 1 ⟨3,true::L,[]⟩ = some ⟨3,false::true::L,[]⟩ := by rfl
  have H := join0 (join0 (join0 (join0 h1 h2) (h3 (ones (2*a+3)))) h4) (h5 (ones (2*a+3)++[false,true]))
  rw [show 7+5*(a+2)+4+(2*a+3)+1=7*a+25 by omega] at H
  unfold mid
  rw [show 2*(a+1)+2=2*a+3+1 by omega,ones_succ,List.cons_append]
  exact H

def period (n : Nat) : Nat := drainCost (n+2)+7*(n+2)+25

theorem growth (n : Nat) : run0 p (period n) (gate n) = some (gate (n+1)) := by
  have h1 := drain (n+2) 0
  rw [Nat.zero_add] at h1
  have H := join0 h1 (finish (n+2))
  unfold period gate
  rw [show n+2+1=n+1+2 by omega] at H
  rw [Nat.add_assoc]
  exact H

theorem drainCost_formula (j : Nat) : drainCost j = 6*j*j+3*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [drainCost,ih,Nat.add_mul,Nat.mul_add,Nat.mul_one]; omega

theorem period_formula (n : Nat) : period n = 6*n*n+34*n+69 := by
  unfold period
  rw [drainCost_formula]
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem first : run0 p 70 ⟨0,[],[]⟩ = some (gate 0) := by rfl

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p gate 70 period first
    (by intro n; rw [period_formula]; omega) growth m hm

#print axioms first
#print axioms growth
#print axioms period_formula
#print axioms never
end BB6.Agent23C1ZeroLE.Defect16808

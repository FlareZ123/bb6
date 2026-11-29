import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.UnaryPair

def p (b : Bool) : PartialMachine := table [21,3,22,25,11,6,16,23,if b then 12 else 8,14,14,0]
abbrev ones (n : Nat) : List Bool := rep [true] n
theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl

def gate (n : Nat) : Z0 := ⟨0,[true],ones (2*n+6)⟩
def mid (v a : Nat) : Z0 := ⟨0,ones v++false::ones a,[true,false]++ones a⟩

theorem popOne (b : Bool) (L R : List Bool) :
    run0 (p b) 3 ⟨0,true::true::L,R⟩ = some ⟨0,true::L,true::R⟩ := by cases b <;> rfl

theorem pop (b : Bool) (n : Nat) (L R : List Bool) :
    run0 (p b) (3*n) ⟨0,true::(ones n++L),R⟩ = some ⟨0,true::L,ones n++R⟩ := by
  simpa only [List.nil_append,List.cons_append] using sweepL (p b) 0 [true] [] [true] [true] 3 (by intro L R; exact popOne b L R) n L R

theorem enter (b : Bool) (n : Nat) : run0 (p b) (2*n+12) (gate n) = some (mid (2*n+4) 1) := by
  have h1 : run0 (p b) 3 (gate n) = some ⟨3,[true,false,true],ones (2*n+5)⟩ := by cases b <;> rfl
  have h2 := sweepR (p b) 3 [true] [] [true] [true] 1 (by intro L R; cases b <;> rfl) (2*n+5) [false,true] []
  simp only [List.nil_append,List.cons_append,List.append_nil,Nat.one_mul] at h2
  have h3 (L : List Bool) : run0 (p b) 4 ⟨3,true::true::true::L,[]⟩ = some ⟨0,true::L,[true,false,true]⟩ := by cases b <;> rfl
  have H := join0 h1 h2
  rw [show 2*n+5=2*n+3+1+1 by omega] at H
  simp only [rep,List.cons_append,List.nil_append] at H
  have H := join0 H (h3 (ones (2*n+3)++[false,true]))
  rw [show 3+(2*n+3+1+1)+4=2*n+12 by omega] at H
  exact H

theorem normalize (b : Bool) (v a : Nat) :
    run0 (p b) (3*v) (mid (v+1) a) = some ⟨0,true::false::ones a,ones (v+1)++false::ones a⟩ := by
  have H := pop b v (false::ones a) ([true,false]++ones a)
  rw [show [true,false]++ones a=ones 1++false::ones a by rfl,← List.append_assoc,← ones_add] at H
  exact H

theorem turn (b : Bool) (v a : Nat) :
    run0 (p b) (v+8) ⟨0,true::false::ones a,ones (v+2)++false::ones a⟩ = some (mid v (a+1)) := by
  have h1 : run0 (p b) 3 ⟨0,true::false::ones a,ones (v+2)++false::ones a⟩ =
    some ⟨3,true::false::true::ones a,ones (v+1)++false::ones a⟩ := by cases b <;> rfl
  have h2 := sweepR (p b) 3 [true] [] [true] [true] 1 (by intro L R; cases b <;> rfl) (v+1) (false::true::ones a) (false::ones a)
  simp only [List.nil_append,List.cons_append,Nat.one_mul] at h2
  have h3 (L R : List Bool) : run0 (p b) 4 ⟨3,true::true::L,false::R⟩ = some ⟨0,L,true::false::true::R⟩ := by cases b <;> rfl
  have H := join0 h1 h2
  simp only [rep,List.cons_append,List.nil_append] at H
  have H := join0 H (h3 (ones v++false::true::ones a) (ones a))
  rw [show 3+(v+1)+4=v+8 by omega] at H
  exact H

theorem reduce (b : Bool) (j a : Nat) :
    run0 (p b) (3*(2*j+1)+(2*j+8)) (mid (2*(j+1)) a) = some (mid (2*j) (a+1)) := by
  have h1 := normalize b (2*j+1) a
  have h2 := turn b (2*j) a
  rw [show 2*(j+1)=2*j+1+1 by omega]
  exact join0 h1 h2

def drainCost : Nat → Nat
  | 0 => 0
  | j+1 => 3*(2*j+1)+(2*j+8)+drainCost j

theorem drain (b : Bool) (j a : Nat) :
    run0 (p b) (drainCost j) (mid (2*j) a) = some (mid 0 (a+j)) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    have H := join0 (reduce b j a) (ih (a+1))
    simpa only [drainCost,show a+1+j=a+(j+1) by omega] using H

theorem finish (b : Bool) (a : Nat) :
    run0 (p b) (3+3*(a+1)) (mid 0 a) = some ⟨0,[true],ones (2*a+2)⟩ := by
  have h1 : run0 (p b) 3 (mid 0 a) = some ⟨0,true::ones (a+1),ones (a+1)⟩ := by cases b <;> rfl
  have h2 := pop b (a+1) [] (ones (a+1))
  rw [List.append_nil,← ones_add,show a+1+(a+1)=2*a+2 by omega] at h2
  exact join0 h1 h2

def period (n : Nat) : Nat := 2*n+12+drainCost (n+2)+(3+3*(n+3+1))

theorem growth (b : Bool) (n : Nat) : run0 (p b) (period n) (gate n) = some (gate (n+1)) := by
  have h1 := enter b n
  have h2 := drain b (n+2) 1
  rw [show 2*(n+2)=2*n+4 by omega,show 1+(n+2)=n+3 by omega] at h2
  have H := join0 (join0 h1 h2) (finish b (n+3))
  unfold period gate
  rw [show 2*(n+1)+6=2*(n+3)+2 by omega]
  exact H

theorem first (b : Bool) : run0 (p b) (if b then 40 else 38) ⟨0,[],[]⟩ = some (gate 0) := by cases b <;> rfl

theorem never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m :=
  never_of_growth (p b) gate (if b then 40 else 38) period (first b)
    (by intro n; unfold period; omega) (growth b) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLE.UnaryPair

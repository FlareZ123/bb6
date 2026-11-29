import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw17ReSweep
open BB6Coverage BB6Coverage.Agent31Pump

def move (w r : Bool) (q : Fin 6) : Option Transition := some (some ⟨w,r,q⟩)

def leftTable (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => move true true 1
  | 0,true => if v then move true false 4 else none
  | 1,false => move true true 2
  | 1,true => move false false 2
  | 2,false => move true false 1
  | 2,true => move false true 3
  | 3,false => move false true 3
  | 3,true => move false true 4
  | 4,false => move true false 5
  | 4,true => move false false 1
  | 5,false => if v then move true true 0 else move false false 1
  | _,_ => none

def rightTable (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => move true true 1
  | 0,true => if v then move true true 3 else none
  | 1,false => move true true 2
  | 1,true => move false false 2
  | 2,false => move true false 1
  | 2,true => move false true 3
  | 3,false => move false true 3
  | 3,true => move false true 4
  | 4,false => move true true 5
  | 5,false => move false true 1
  | 5,true => if v then move true false 0 else move false true 4
  | _,_ => none

abbrev Z4 : List Bool := [false,false,false,false]
abbrev O3 : List Bool := [true,false,false,false]
abbrev U : List Bool := [true,true]
abbrev P : List Bool := [false,true]
abbrev Q : List Bool := [true,false]
abbrev Z3 : List Bool := [false,false,false]

def lcost (v : Bool) : Nat := if v then 12 else 10

theorem l_one (v : Bool) (L R : List Bool) :
    run0 (leftTable v) (lcost v) ⟨4,Z4++U++L,R⟩ = some ⟨4,Z4++L,U++R⟩ := by
  cases v <;> rfl

theorem l_turn (v : Bool) (R : List Bool) :
    run0 (leftTable v) (lcost v) ⟨4,Z4,R⟩ = some ⟨4,O3++[true],R⟩ := by
  cases v <;> rfl

theorem l_right (v : Bool) (L R : List Bool) :
    run0 (leftTable v) 18 ⟨4,O3++L,U++R⟩ = some ⟨4,O3++U++L,R⟩ := by
  cases v <;> rfl

theorem l_finish (v : Bool) (L : List Bool) :
    run0 (leftTable v) 9 ⟨4,O3++L,[]⟩ = some ⟨4,Z4++[true]++L,[]⟩ := by
  cases v <;> rfl

def lfamily (k : Nat) : Z0 := ⟨4,Z4++rep U k,[]⟩
def ltotal (v : Bool) (k : Nat) : Nat := lcost v * k + lcost v + 18*k + 9

theorem l_initial (v : Bool) : run0 (leftTable v) 7 ⟨0,[],[]⟩ = some (lfamily 0) := by
  cases v <;> rfl

theorem l_rotation (k : Nat) : [true] ++ rep U k ++ [true] = rep U (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc] at ih ⊢
    change true :: true :: ([true] ++ (rep U k ++ [true])) = _
    rw [ih]
    rfl

theorem l_growth (v : Bool) (k : Nat) :
    run0 (leftTable v) (ltotal v k) (lfamily k) = some (lfamily (k+1)) := by
  have hs := sweepL (leftTable v) 4 Z4 [] U U (lcost v) (by
    intro L R; simpa using l_one v L R) k [] []
  have ht := l_turn v (rep U k)
  have hr := sweepR (leftTable v) 4 O3 [] U U 18 (by
    intro L R; simpa using l_right v L R) k [true] []
  have hf := l_finish v (rep U k ++ [true])
  simp only [List.append_nil,List.nil_append] at hs hr
  have h1 := join0 hs ht
  have h2 := join0 h1 hr
  have h3 := join0 h2 (by simpa only [List.append_assoc] using hf)
  have hrot := l_rotation k
  simp only [List.append_assoc] at hrot h3
  rw [hrot] at h3
  exact h3

/-- Alternating-symbol pair: left transfer preserves 01, while the right
    transfer reads 10 and writes 01. -/
def rcost (v : Bool) : Nat := if v then 4 else 2

def rfamily (k : Nat) : Z0 := ⟨5,rep P (k+1)++Z3++rep Q k,[]⟩
def rtotal (v : Bool) (k : Nat) : Nat := 4 + 2*(k+1) + 5 + rcost v*k + (rcost v+1)

theorem r_initial (v : Bool) : run0 (rightTable v) 8 ⟨0,[],[]⟩ = some (rfamily 0) := by
  cases v <;> rfl

theorem r_start (v : Bool) (L : List Bool) :
    run0 (rightTable v) 4 ⟨5,P++L,[]⟩ = some ⟨2,P++L,P⟩ := by
  cases v <;> rfl

theorem r_left (v : Bool) (L R : List Bool) :
    run0 (rightTable v) 2 ⟨2,P++L,R⟩ = some ⟨2,L,P++R⟩ := by
  cases v <;> rfl

theorem r_turn (v : Bool) (L R : List Bool) :
    run0 (rightTable v) 5 ⟨2,Z3++L,[false,true,false]++R⟩ =
      some ⟨4,Z4++Q++L,R⟩ := by
  cases v <;> rfl

theorem r_right (v : Bool) (L R : List Bool) :
    run0 (rightTable v) (rcost v) ⟨4,[false]++L,Q++R⟩ =
      some ⟨4,[false]++P++L,R⟩ := by
  cases v <;> rfl

theorem r_finish (v : Bool) (L : List Bool) :
    run0 (rightTable v) (rcost v+1) ⟨4,[false]++L,[true]⟩ =
      some ⟨5,P++P++L,[]⟩ := by
  cases v <;> rfl

theorem r_growth (v : Bool) (k : Nat) :
    run0 (rightTable v) (rtotal v k) (rfamily k) = some (rfamily (k+1)) := by
  have h1 := r_start v (rep P k ++ Z3 ++ rep Q k)
  have h2 := sweepL (rightTable v) 2 [] [] P P 2 (by
    intro L R; simpa using r_left v L R) (k+1) (Z3 ++ rep Q k) P
  simp only [List.nil_append] at h2
  rw [rep_snoc P (k+1)] at h2
  have h2' : run0 (rightTable v) (2*(k+1)) ⟨2,rep P (k+1) ++ (Z3 ++ rep Q k),P⟩ =
      some ⟨2,Z3 ++ rep Q k,[false,true,false] ++ ([true] ++ rep P k)⟩ := by
    simpa only [rep,List.append_assoc,P,List.cons_append,List.nil_append] using h2
  have h12 := join0 (by simpa only [rep,List.append_assoc] using h1) h2'
  have h3 := r_turn v (rep Q k) ([true] ++ rep P k)
  have h123 := join0 h12 h3
  have h4 := sweepR (rightTable v) 4 [false] [] Q P (rcost v) (by
    intro L R; simpa using r_right v L R) k (Z3++Q++rep Q k) [true]
  simp only [List.nil_append] at h4
  have h4' : run0 (rightTable v) (rcost v*k) ⟨4,Z4++Q++rep Q k,[true]++rep P k⟩ =
      some ⟨4,[false]++rep P k++(Z3++Q++rep Q k),[true]⟩ := by
    rw [show [true]++rep P k=rep Q k++[true] from rotate true [false] k]
    simpa only [List.append_assoc,Z4,Z3,List.cons_append,List.nil_append] using h4
  have h1234 := join0 h123 h4'
  have h5 := r_finish v (rep P k++(Z3++Q++rep Q k))
  have h12345 := join0 h1234 (by simpa only [List.append_assoc] using h5)
  simpa only [rtotal,rfamily,rep,List.append_assoc] using h12345

theorem left_never (v : Bool) (m : Machine) (hm : compatible (leftTable v) m) : NeverHalts m :=
  never_of_growth (leftTable v) lfamily 7 (ltotal v) (l_initial v)
    (by intro k; cases v <;> simp [ltotal,lcost] <;> omega)
    (l_growth v) m hm

theorem right_never (v : Bool) (m : Machine) (hm : compatible (rightTable v) m) : NeverHalts m :=
  never_of_growth (rightTable v) rfamily 8 (rtotal v) (r_initial v)
    (by intro k; cases v <;> simp [rtotal,rcost] <;> omega)
    (r_growth v) m hm

#print axioms left_never
#print axioms right_never
end BB6.Agent9Raw17ReSweep

namespace BB6Generated.Raw17ReSweepL0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent9Raw17ReSweep
def sourceTable : PartialMachine := leftTable false
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (left_never false m hm)
#print axioms safe
end BB6Generated.Raw17ReSweepL0

namespace BB6Generated.Raw17ReSweepL1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent9Raw17ReSweep
def sourceTable : PartialMachine := leftTable true
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (left_never true m hm)
#print axioms safe
end BB6Generated.Raw17ReSweepL1

namespace BB6Generated.Raw17ReSweepR0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent9Raw17ReSweep
def sourceTable : PartialMachine := rightTable false
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (right_never false m hm)
#print axioms safe
end BB6Generated.Raw17ReSweepR0

namespace BB6Generated.Raw17ReSweepR1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent9Raw17ReSweep
def sourceTable : PartialMachine := rightTable true
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (right_never true m hm)
#print axioms safe
end BB6Generated.Raw17ReSweepR1

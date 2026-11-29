import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw133Odometer
open Agent31Pump Agent50Zipper BB6.Agent13BlankDelay

/-- Both exact residual cylinders have an arbitrary A1 entry. -/
def p (b : Bool) : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => if b then some (some ⟨true,true,1⟩) else some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,0⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨false,false,3⟩)
  | (4,false) => some (some ⟨false,true,3⟩)
  | (4,true) => some (some ⟨true,false,5⟩)
  | (5,false) => some (some ⟨false,true,0⟩)
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none

def D0 : List Bool := [false,false,false,false,false]
def D1 : List Bool := [true,true,false,false,false]
def D2 : List Bool := [false,false,true,true,false]
def D3 : List Bool := [true,true,false,true,false]
def O5 : List Bool := [true,true,true,true,true]
def S1 : List Bool := [true,true,false]
def oneCost (b : Bool) : Nat := if b then 12 else 16
def carryCost (b : Bool) : Nat := if b then 5 else 9

def carry (k : Nat) (R : List Bool) : Z0 := ⟨0,[false] ++ rep O5 k ++ [false],R⟩
def word (R : List Bool) : Z0 := carry 0 R
def turn (k : Nat) (R : List Bool) : Z0 := ⟨5,[true] ++ rep O5 k ++ [false],R⟩

theorem local0 (b : Bool) (L R : List Bool) :
    run0 (p b) 8 ⟨0,false::L,D0++R⟩ = some ⟨5,true::L,D1++R⟩ := by cases b <;> rfl
theorem local1 (b : Bool) (L R : List Bool) :
    run0 (p b) (oneCost b) ⟨0,false::L,D1++R⟩ = some ⟨5,true::L,D2++R⟩ := by cases b <;> rfl
theorem local2 (b : Bool) (L R : List Bool) :
    run0 (p b) 6 ⟨0,false::L,D2++R⟩ = some ⟨5,true::L,D3++R⟩ := by cases b <;> rfl
theorem local3 (b : Bool) (L R : List Bool) :
    run0 (p b) (carryCost b) ⟨0,false::L,D3++R⟩ = some ⟨0,false::(O5++L),R⟩ := by cases b <;> rfl
theorem localNil (b : Bool) (L : List Bool) :
    run0 (p b) 8 ⟨0,false::L,[]⟩ = some ⟨5,true::L,S1⟩ := by cases b <;> rfl
theorem localShort (b : Bool) (L : List Bool) :
    run0 (p b) (oneCost b) ⟨0,false::L,S1⟩ = some ⟨5,true::L,D2⟩ := by cases b <;> rfl

theorem sweepOne (b : Bool) (L R : List Bool) :
    run0 (p b) 5 ⟨5,[true]++O5++L,R⟩ = some ⟨5,[true]++L,D0++R⟩ := by cases b <;> rfl

theorem reset (b : Bool) (k : Nat) (R : List Bool) :
    run0 (p b) (5*k+2) (turn k R) = some (word (rep D0 k++R)) := by
  have hs := sweepL (p b) 5 [true] [] O5 D0 5 (sweepOne b) k [false] R
  have hs' : run0 (p b) (5*k) (turn k R) = some ⟨5,[true,false],rep D0 k++R⟩ := by
    simpa [turn] using hs
  have h2 : run0 (p b) 2 ⟨5,[true,false],rep D0 k++R⟩ = some (word (rep D0 k++R)) := by cases b <;> rfl
  exact join0 hs' h2

/-- Arbitrarily long finite radix-four words, including a short high digit 1. -/
inductive Good : List Bool → Prop
  | nil : Good []
  | short : Good S1
  | full0 {R : List Bool} : Good R → Good (D0++R)
  | full1 {R : List Bool} : Good R → Good (D1++R)
  | full2 {R : List Bool} : Good R → Good (D2++R)
  | full3 {R : List Bool} : Good R → Good (D3++R)

theorem zeroPrefix (k : Nat) (R : List Bool) (h : Good R) : Good (rep D0 k++R) := by
  induction k with
  | zero => simpa [rep] using h
  | succ k ih => simpa only [rep,List.append_assoc] using Good.full0 ih

theorem finish (b : Bool) (k : Nat) (R S : List Bool) (n : Nat)
    (h : run0 (p b) n (carry k R) = some (turn k S)) (hg : Good S) :
    ∃ t T, 0 < t ∧ Good T ∧ run0 (p b) t (carry k R) = some (word T) := by
  exact ⟨n+(5*k+2),rep D0 k++S,by omega,zeroPrefix k S hg,join0 h (reset b k S)⟩

/-- Induction on the digit grammar handles arbitrary carry chains. -/
theorem progress (b : Bool) (R : List Bool) (hg : Good R) (k : Nat) :
    ∃ t T, 0 < t ∧ Good T ∧ run0 (p b) t (carry k R) = some (word T) := by
  induction hg generalizing k with
  | nil => exact finish b k [] S1 8 (localNil b _) Good.short
  | short => exact finish b k S1 D2 (oneCost b) (localShort b _) (Good.full2 Good.nil)
  | @full0 R h ih => exact finish b k (D0++R) (D1++R) 8 (local0 b _ _) (Good.full1 h)
  | @full1 R h ih => exact finish b k (D1++R) (D2++R) (oneCost b) (local1 b _ _) (Good.full2 h)
  | @full2 R h ih => exact finish b k (D2++R) (D3++R) 6 (local2 b _ _) (Good.full3 h)
  | @full3 R h ih =>
    obtain ⟨t,T,ht,hT,hr⟩ := ih (k+1)
    have hc : run0 (p b) (carryCost b) (carry k (D3++R)) = some (carry (k+1) R) := by
      simpa only [carry,rep,List.cons_append,List.nil_append,List.append_assoc] using local3 b (rep O5 k++[false]) R
    exact ⟨carryCost b+t,T,by omega,hT,join0 hc hr⟩

theorem first (b : Bool) : run0 (p b) 10 ⟨0,[],[]⟩ = some (word S1) := by cases b <;> rfl

theorem arbitrarilyLong (b : Bool) (n : Nat) :
    ∃ t R, n ≤ t ∧ Good R ∧ run0 (p b) t ⟨0,[],[]⟩ = some (word R) := by
  induction n with
  | zero => exact ⟨10,S1,by omega,Good.short,first b⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨u,S,hu,hs,hm⟩ := progress b R hg 0
    exact ⟨t+u,S,by omega,hs,join0 hr hm⟩

theorem all_time_never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hgood,hr⟩ := arbitrarilyLong b n
  have hz : (zrun (p b) t start).map project = some (word R) :=
    (run_project (p b) t start).trans hr
  cases h : zrun (p b) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (p b) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms progress
#print axioms arbitrarilyLong
#print axioms all_time_never
end BB6Coverage.Agent1Raw133Odometer

namespace BB6Generated.Raw133Odometer
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent1Raw133Odometer

def sourceRB : PartialMachine := p true
def sourceLC : PartialMachine := p false

theorem safeRB (m : Machine) (hm : compatible sourceRB m) : WeightedBound 1000 m :=
  weighted_never 1000 m (all_time_never true m hm)
theorem safeLC (m : Machine) (hm : compatible sourceLC m) : WeightedBound 1000 m :=
  weighted_never 1000 m (all_time_never false m hm)
#print axioms safeRB
#print axioms safeLC
end BB6Generated.Raw133Odometer

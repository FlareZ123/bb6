import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent17Raw133LeftOdoRE
open Agent31Pump Agent50Zipper BB6.Agent13BlankDelay

/-- Raw133 E0=0RE/E1=1LC residual, A1 arbitrary. -/
def p : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,5⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,false,3⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨true,false,0⟩)
  | (4,false) => some (some ⟨false,true,4⟩)
  | (4,true) => some (some ⟨true,false,2⟩)
  | (5,false) => some (some ⟨false,false,3⟩)
  | (5,true) => some (some ⟨false,true,5⟩)
  | _ => none

def D0 : List Bool := [false,false,false]
def D1 : List Bool := [false,true,false]
def D2 : List Bool := [false,false,true]
def D3 : List Bool := [false,true,true]
def O3 : List Bool := [true,true,true]
def S1 : List Bool := [false,true]
def word (R : List Bool) : Z0 := ⟨5,false::R,[]⟩
def carry (k : Nat) (L : List Bool) : Z0 := ⟨3,L,rep O3 k++[false]⟩
def atF (S R : List Bool) : Z0 := ⟨5,R.headD false::S,R.tail⟩
def turn (k : Nat) (S : List Bool) : Z0 := atF S (rep O3 k++[false])

theorem local0 (L R : List Bool) : run0 p 7 ⟨3,D0++L,R⟩ = some (atF (D1++L) R) := by rfl
theorem local1 (L R : List Bool) : run0 p 7 ⟨3,D1++L,R⟩ = some (atF (D2++L) R) := by rfl
theorem local2 (L R : List Bool) : run0 p 7 ⟨3,D2++L,R⟩ = some (atF (D3++L) R) := by rfl
theorem local3 (L R : List Bool) : run0 p 3 ⟨3,D3++L,R⟩ = some ⟨3,L,O3++R⟩ := by rfl
theorem localNil (R : List Bool) : run0 p 7 ⟨3,[],R⟩ = some (atF S1 R) := by rfl
theorem localShort (R : List Bool) : run0 p 7 ⟨3,S1,R⟩ = some (atF D2 R) := by rfl

theorem turnOne (S R : List Bool) : run0 p 3 (atF S (O3++R)) = some (atF (D0++S) R) := by rfl
theorem reset (k : Nat) (S : List Bool) : run0 p (3*k) (turn k S) = some (word (rep D0 k++S)) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 p 3 (turn (k+1) S) = some (turn k (D0++S)) := by
      simpa only [turn,rep,List.append_assoc] using turnOne S (rep O3 k++[false])
    have h2 := ih (D0++S)
    have H := join0 h1 h2
    rw [Nat.mul_succ, Nat.add_comm (3*k) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep D0 k) D0 S,rep_snoc D0 k] using H

/-- Little-endian radix-four digits with a zero separator before each pair. -/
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

theorem finish (k : Nat) (R S : List Bool) (n : Nat) (hn : 0 < n)
    (h : run0 p n (carry k R) = some (turn k S)) (hg : Good S) :
    ∃ t T, 0 < t ∧ Good T ∧ run0 p t (carry k R) = some (word T) := by
  exact ⟨n+3*k,rep D0 k++S,by omega,zeroPrefix k S hg,join0 h (reset k S)⟩

theorem progress (R : List Bool) (hg : Good R) (k : Nat) :
    ∃ t T, 0 < t ∧ Good T ∧ run0 p t (carry k R) = some (word T) := by
  induction hg generalizing k with
  | nil => exact finish k [] S1 7 (by decide) (localNil _) Good.short
  | short => exact finish k S1 D2 7 (by decide) (localShort _) (Good.full2 Good.nil)
  | @full0 R h ih => exact finish k (D0++R) (D1++R) 7 (by decide) (local0 _ _) (Good.full1 h)
  | @full1 R h ih => exact finish k (D1++R) (D2++R) 7 (by decide) (local1 _ _) (Good.full2 h)
  | @full2 R h ih => exact finish k (D2++R) (D3++R) 7 (by decide) (local2 _ _) (Good.full3 h)
  | @full3 R h ih =>
    obtain ⟨t,T,ht,hT,hr⟩ := ih (k+1)
    have hc : run0 p 3 (carry k (D3++R)) = some (carry (k+1) R) := by
      simpa only [carry,rep,List.append_assoc] using local3 R (rep O3 k++[false])
    exact ⟨3+t,T,by omega,hT,join0 hc hr⟩

theorem first : run0 p 20 ⟨0,[],[]⟩ = some (word (D0++S1)) := by rfl
theorem startCarry (R : List Bool) : run0 p 1 (word R) = some (carry 0 R) := by rfl

theorem arbitrarilyLong (n : Nat) :
    ∃ t R, n ≤ t ∧ Good R ∧ run0 p t ⟨0,[],[]⟩ = some (word R) := by
  induction n with
  | zero => exact ⟨20,D0++S1,by omega,Good.full0 Good.short,first⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hgood,hr⟩ := ih
    obtain ⟨u,S,hu,hs,hm⟩ := progress R hgood 0
    exact ⟨t+(1+u),S,by omega,hs,join0 hr (join0 (startCarry R) hm)⟩

theorem all_time_never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hgood,hr⟩ := arbitrarilyLong n
  have hz : (zrun p t start).map project = some (word R) :=
    (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms progress
#print axioms arbitrarilyLong
#print axioms all_time_never
end BB6Coverage.Agent17Raw133LeftOdoRE

namespace BB6Generated.Raw133LeftOdoRE
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6Coverage.Agent17Raw133LeftOdoRE.p
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6Coverage.Agent17Raw133LeftOdoRE.all_time_never m hm)
#print axioms safe
end BB6Generated.Raw133LeftOdoRE

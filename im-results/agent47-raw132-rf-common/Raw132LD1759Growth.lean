import SweepPumping
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent10Raw132LD1759Growth
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact Raw132 residual E0=1LD/E1=1RE/1759. F1 is unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | _,_ => none

def hub (n : Nat) : Z0 := ⟨5, false :: List.replicate (2*n+5) true, []⟩
def initial : Z0 := ⟨0, [], []⟩
theorem blank_to_hub1Hub : run0 table 41 initial = some (hub 1) := by decide

abbrev O : List Bool := [true,true]
abbrev Z : List Bool := [true,false]

def counter (w : List Bool) : Z0 := ⟨4,[false,false],w⟩

/-- Start the rightward scan by temporarily setting the leading zero. -/
theorem scanStart (R : List Bool) :
    run0 table 2 (counter R) = some ⟨4,[true,false],R⟩ := by
  cases R <;> rfl

/-- The E scan consumes any number of pairs of ones. -/
theorem scanPair (L R : List Bool) :
    run0 table 2 ⟨4,true::L,O++R⟩ = some ⟨4,true::(O++L),R⟩ := by rfl

theorem scanPairs (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨4,true::L,rep O k++R⟩ =
      some ⟨4,true::(rep O k++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (scanPair L (rep O k++R)) (ih (O++L))
    rw [show 2*(k+1)=2+2*k by omega]
    simpa only [rep,List.append_assoc,←List.append_assoc (rep O k) O L,rep_snoc O k] using h

/-- Turn at the first zero bit, setting it to one. -/
theorem turnBit (L R : List Bool) :
    run0 table 4 ⟨4,true::L,true::false::R⟩ = some ⟨0,true::L,true::true::R⟩ := by rfl

/-- The A/D scan clears pairs on its way to the left. -/
theorem clearPair (L R : List Bool) :
    run0 table 2 ⟨0,O++L,R⟩ = some ⟨0,L,Z++R⟩ := by rfl

theorem clearPairs (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨0,rep O k++L,R⟩ =
      some ⟨0,L,rep Z k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (clearPair (rep O k++L) R) (ih (Z++R))
    rw [show 2*(k+1)=2+2*k by omega]
    simpa only [rep,List.append_assoc,←List.append_assoc (rep Z k) Z R,rep_snoc Z k] using h

/-- Restore the leading zero. -/
theorem scanFinish (R : List Bool) :
    run0 table 2 ⟨0,[true,false],R⟩ = some (counter R) := by
  cases R <;> rfl

/-- Moving a leading 1 past any number of pairs of ones. -/
theorem commuteOne (k : Nat) (L : List Bool) :
    true::(rep O k++L) = rep O k++true::L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,O,List.cons_append,List.nil_append]
    exact congrArg (fun x => true::true::x) ih

/-- Universal binary increment, independent of the high-bit suffix. -/
theorem increment (k : Nat) (R : List Bool) :
    run0 table (8+4*k) (counter (rep O k++true::false::R)) =
      some (counter (rep Z k++true::true::R)) := by
  have h1 := scanStart (rep O k++true::false::R)
  have h2 := scanPairs k [false] (true::false::R)
  have h3 := turnBit (rep O k++[false]) R
  rw [commuteOne] at h3
  have h2' : run0 table (2*k) ⟨4,[true,false],rep O k++true::false::R⟩ =
      some ⟨4,rep O k++[true,false],true::false::R⟩ := by
    simpa only [commuteOne] using h2
  have h4 := clearPairs k [true,false] (true::true::R)
  have h5 := scanFinish (rep Z k++true::true::R)
  have h := join0 (join0 (join0 (join0 h1 h2') h3) h4) h5
  simpa only [show 2+2*k+4+2*k+2=8+4*k by omega] using h

/-- Full pass over k low bits, with an arbitrary untouched higher suffix. -/
def passCost : Nat → Nat
  | 0 => 0
  | k+1 => passCost k + (8+4*k) + passCost k

theorem pass (k : Nat) (R : List Bool) :
    run0 table (passCost k) (counter (rep Z k++R)) =
      some (counter (rep O k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (Z++R)
    have h2 := increment k R
    have h3 := ih (O++R)
    have h := join0 (join0 h1 h2) h3
    simpa only [passCost,rep,←List.append_assoc,rep_snoc] using h

/-- Entry from the F hub, with width k=n+1. -/
theorem entryStart (L : List Bool) :
    run0 table 1 ⟨5,false::L,[]⟩ = some ⟨0,L,[false]⟩ := by rfl

theorem entryFinish (R : List Bool) :
    run0 table 2 ⟨0,[true],R⟩ = some (counter R) := by rfl

theorem repOnes (k : Nat) : rep O k = List.replicate (2*k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 2*(k+1)=2*k+1+1 by omega]
    rfl

theorem entry (n : Nat) :
    run0 table (2*n+7) (hub n) =
      some (counter (rep Z (n+1)++[true,false,false])) := by
  have h1 := entryStart (List.replicate (2*n+5) true)
  have h2 := clearPairs (n+2) [true] [false]
  have h3 := entryFinish (rep Z (n+2)++[false])
  have hL : rep O (n+2)++[true] = List.replicate (2*n+5) true := by
    rw [repOnes,show [true] = List.replicate 1 true by rfl,List.replicate_append_replicate]
    congr 1
  rw [hL] at h2
  have h := join0 (join0 h1 h2) h3
  have hR : rep Z (n+2)++[false] = rep Z (n+1)++[true,false,false] := by
    rw [show rep Z (n+2)=rep Z (n+1)++Z by rw [rep_snoc]; rfl]
    rw [List.append_assoc]
    rfl
  simpa only [hub,hR,show 1+2*(n+2)+2=2*n+7 by omega] using h

/-- Turn at the right blank after pass two. -/
theorem turnEnd (L : List Bool) :
    run0 table 3 ⟨4,true::true::L,[false]⟩ = some ⟨0,true::L,[true,true]⟩ := by rfl

/-- The next delimiter must be one; the last step reads it. -/
theorem fillPair (L R : List Bool) :
    run0 table 4 ⟨0,false::L,Z++true::R⟩ = some ⟨0,false::(O++L),true::R⟩ := by rfl

theorem fillPairs (k : Nat) (L R : List Bool) :
    run0 table (4*k) ⟨0,false::L,rep Z k++true::R⟩ =
      some ⟨0,false::(rep O k++L),true::R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 table 4 ⟨0,false::L,Z++(rep Z k++true::R)⟩ =
        some ⟨0,false::(O++L),rep Z k++true::R⟩ := by
      cases k <;> rfl
    have h := join0 h1 (ih (O++L))
    rw [show 4*(k+1)=4+4*k by omega]
    simpa only [rep,List.append_assoc,←List.append_assoc (rep O k) O L,rep_snoc O k] using h

theorem finishHub (L : List Bool) :
    run0 table 3 ⟨0,false::L,[true,true]⟩ = some ⟨5,false::true::true::true::L,[]⟩ := by rfl

theorem final (n : Nat) :
    run0 table (8*n+24) (counter (rep O (n+1)++[true,true,false])) =
      some (hub (n+1)) := by
  let k := n+2
  have hR : rep O (n+1)++[true,true,false] = rep O k++[false] := by
    change rep O (n+1)++(O++[false]) = rep O (n+2)++[false]
    rw [←List.append_assoc,rep_snoc]
    rfl
  rw [hR]
  have h1 := scanStart (rep O k++[false])
  have h2 := scanPairs k [false] [false]
  have h3 : run0 table 3 ⟨4,true::(rep O k++[false]),[false]⟩ =
      some ⟨0,rep O k++[false],[true,true]⟩ := by
    exact turnEnd (true::(rep O (n+1)++[false]))
  have h4 := clearPairs k [false] [true,true]
  have h5 := fillPairs k [] [true]
  simp only [List.append_nil] at h5
  have h6 := finishHub (rep O k)
  have h := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have hL : true::true::true::rep O k = List.replicate (2*(n+1)+5) true := by
    rw [repOnes,show 2*(n+1)+5=2*k+1+1+1 by dsimp [k]; omega]
    rfl
  simpa only [hub,hL,show 2+2*k+3+2*k+4*k+3=8*n+24 by dsimp [k]; omega] using h

/-- The two complete passes and the bridge compose to a hub expansion. -/
def hubCost (n : Nat) := (2*n+7)+passCost (n+1)+(8+4*(n+1))+passCost (n+1)+(8*n+24)

theorem hubStep (n : Nat) :
    run0 table (hubCost n) (hub n) = some (hub (n+1)) := by
  have h1 := entry n
  have h2 := pass (n+1) [true,false,false]
  have h3 := increment (n+1) [false]
  have h4 := pass (n+1) [true,true,false]
  have h5 := final n
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem hubCost_positive (n : Nat) : 0 < hubCost n := by
  unfold hubCost
  omega

/-- Exact closed pass cost, in subtraction-free form. -/
theorem passCost_closed (k : Nat) : passCost k + 4*k+12 = 12*2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [passCost,Nat.pow_succ]
    omega

theorem hubCost_closed (n : Nat) : hubCost n = 48*2^n+6*n+11 := by
  have h := passCost_closed (n+1)
  rw [Nat.pow_succ] at h
  unfold hubCost
  omega

/-- The absolute time is indexed by n+1, with the first hub at n=0. -/
def elapsed : Nat → Nat
  | 0 => 41
  | n+1 => elapsed n + hubCost (n+1)

theorem blank_elapsed (n : Nat) :
    run0 table (elapsed n) initial = some (hub (n+1)) := by
  induction n with
  | zero => exact blank_to_hub1Hub
  | succ n ih => exact join0 ih (hubStep (n+1))

theorem elapsed_closed (n : Nat) :
    elapsed n + 66 = 48*2^(n+1)+3*(n+1)*(n+1)+8*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [elapsed,hubCost_closed,show (2:Nat)^(n+1+1)=2^(n+1)*2 by rfl]
    simp only [Nat.mul_add,Nat.add_mul] at ih ⊢
    omega

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => hub (n+1)) 41 (fun n => hubCost (n+1))
    blank_to_hub1Hub (fun n => hubCost_positive (n+1)) (fun n => hubStep (n+1)) m hm

open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

theorem table_eq : table = FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover (B : Nat) : Cover (WeightedBound B)
    (FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible table m := by rw [table_eq]; exact hm
  exact weighted_of_never B m (never m h)

#print axioms blank_elapsed
#print axioms elapsed_closed
#print axioms increment
#print axioms pass
#print axioms hubStep
#print axioms hubCost_closed
#print axioms table_eq
#print axioms never
#print axioms cover
end BB6.Agent10Raw132LD1759Growth

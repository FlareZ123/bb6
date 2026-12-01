import SweepPumping
import ZipAuditCore
import SparseBlankDelay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent42Raw40A1LEE01RA323
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true
theorem uAdd (a b : Nat) : U (a+b) = U a ++ U b :=
  List.replicate_append_replicate.symm
theorem uSucc (n : Nat) : U (n+1) = true::U n := List.replicate_succ
theorem uPush (n : Nat) (L : List Bool) : U n ++ true::L = U (n+1) ++ L := by
  change U n ++ (U 1 ++ L) = _
  rw [← List.append_assoc, ← uAdd]

/-- Seven primitive moves transfer one leading 1 from the right to the
    left of the scanned zero, preserving the two-one right lookahead. -/
theorem scanStep (L R : List Bool) :
    run0 table 7 ⟨1,false::L,U 3++R⟩ =
      some ⟨1,false::true::L,U 2++R⟩ := by rfl

theorem scanStepStart (R : List Bool) :
    run0 table 7 ⟨1,[],U 3++R⟩ =
      some ⟨1,[false,true],U 2++R⟩ := by rfl

theorem scan (k : Nat) (L R : List Bool) :
    run0 table (7*k) ⟨1,false::L,U (k+2)++R⟩ =
      some ⟨1,false::(U k++L),U 2++R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := scanStep L (U k++R)
    have h1' : run0 table 7 ⟨1,false::L,U (k+1+2)++R⟩ =
        some ⟨1,false::true::L,U (k+2)++R⟩ := by
      simpa only [← List.append_assoc, ← uAdd,
        show 3+k=k+1+2 by omega, show 2+k=k+2 by omega] using h1
    have h := join0 h1' (ih (true::L))
    simpa only [uPush, show 7+7*k=7*(k+1) by omega] using h

theorem scanStart (k : Nat) (R : List Bool) :
    run0 table (7*(k+1)) ⟨1,[],U (k+3)++R⟩ =
      some ⟨1,false::U (k+1),U 2++R⟩ := by
  have h1 := scanStepStart (U k++R)
  have h1' : run0 table 7 ⟨1,[],U (k+3)++R⟩ =
      some ⟨1,[false,true],U (k+2)++R⟩ := by
    simpa only [← List.append_assoc, ← uAdd,
      show 3+k=k+3 by omega, show 2+k=k+2 by omega] using h1
  have h := join0 h1' (scan k [true] R)
  have hu := uPush k []
  simp only [List.append_nil] at hu
  simpa only [hu, show 7+7*k=7*(k+1) by omega] using h

theorem pairMark (L R : List Bool) :
    run0 table 7 ⟨1,false::L,U 2++false::R⟩ =
      some ⟨0,L,U 4++R⟩ := by rfl

theorem pairEnd (L : List Bool) :
    run0 table 7 ⟨1,false::L,U 2⟩ =
      some ⟨0,L,U 4⟩ := by rfl

theorem retreat (k : Nat) (R : List Bool) :
    run0 table 2 ⟨0,U (k+2),U 4++R⟩ =
      some ⟨1,U k,false::(U 5++R)⟩ := by
  rw [show k+2=k+1+1 by omega,uSucc,uSucc]
  rfl

theorem back (k : Nat) (R : List Bool) :
    run0 table k ⟨1,U k,R⟩ = some ⟨1,[],U k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 table 1 ⟨1,U (k+1),R⟩ =
        some ⟨1,U k,true::R⟩ := by rw [uSucc]; rfl
    have h := join0 h1 (ih (true::R))
    simpa only [uPush, Nat.add_comm 1 k] using h

/-- Decrease the leading run by four and increase the trailing run by
    five. This is a true arbitrary-length macro, not a bounded trace. -/
theorem drainMark (k b : Nat) :
    run0 table (8*k+23) ⟨1,[],U (k+4)++false::U b⟩ =
      some ⟨1,[],U k++false::U (b+5)⟩ := by
  have h0 := scanStart (k+1) (false::U b)
  rw [show k+1+3=k+4 by omega,show k+1+1=k+2 by omega] at h0
  have h1 := pairMark (U (k+2)) (U b)
  have h2 := retreat k (U b)
  have h3 := back k (false::(U 5++U b))
  have h := join0 (join0 (join0 h0 h1) h2) h3
  simpa only [← uAdd, show 5+b=b+5 by omega,
    show 7*(k+2)+7+2+k=8*k+23 by omega] using h

theorem drainEnd (k : Nat) :
    run0 table (8*k+23) ⟨1,[],U (k+4)⟩ =
      some ⟨1,[],U k++false::U 5⟩ := by
  have h0 := scanStart (k+1) []
  rw [show k+1+3=k+4 by omega,show k+1+1=k+2 by omega] at h0
  simp only [List.append_nil] at h0
  have h1 := pairEnd (U (k+2))
  have h2 := retreat k []
  simp only [List.append_nil] at h2
  have h := join0 (join0 (join0 h0 h1) h2) (back k (false::U 5))
  simpa only [show 7*(k+2)+7+2+k=8*k+23 by omega] using h

theorem finish0 (b : Nat) :
    run0 table 7 ⟨1,[],false::U (b+1)⟩ =
      some ⟨1,[],U (b+3)⟩ := by
  rw [uSucc b, show b+3=3+b by omega,uAdd 3 b]
  rfl

theorem finish2 (b : Nat) :
    run0 table 10 ⟨1,[],U 2++false::U b⟩ =
      some ⟨1,[],U (b+5)⟩ := by
  rw [show b+5=5+b by omega,uAdd 5 b]
  rfl

theorem finish3 (b : Nat) :
    run0 table 25 ⟨1,[],U 3++false::U b⟩ =
      some ⟨1,[],U (b+7)⟩ := by
  rw [show b+7=7+b by omega,uAdd 7 b]
  rfl

theorem finish1 (b : Nat) :
    run0 table 2 ⟨1,[],true::false::U b⟩ =
      some ⟨5,[false,false,true],U b⟩ := by rfl

def drainCost : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r => 8*(4*k+r)+23 + drainCost k r

theorem drainMany (k r b : Nat) :
    run0 table (drainCost k r) ⟨1,[],U (4*k+r)++false::U b⟩ =
      some ⟨1,[],U r++false::U (b+5*k)⟩ := by
  induction k generalizing b with
  | zero => simp [drainCost,run0]
  | succ k ih =>
    have h := join0 (drainMark (4*k+r) b) (ih (b+5))
    simpa only [drainCost,show 4*(k+1)+r=4*k+r+4 by omega,
      show b+5+5*k=b+5*(k+1) by omega] using h

def pureCost (k r : Nat) : Nat := 8*(4*k+r)+23+drainCost k r

theorem drainPure (k r : Nat) :
    run0 table (pureCost k r) ⟨1,[],U (4*(k+1)+r)⟩ =
      some ⟨1,[],U r++false::U (5*(k+1))⟩ := by
  have h := join0 (drainEnd (4*k+r)) (drainMany k r 5)
  simpa only [pureCost,show 4*(k+1)+r=4*k+r+4 by omega,
    show 5+5*k=5*(k+1) by omega] using h

theorem epoch0 (k : Nat) :
    run0 table (pureCost k 0+7) ⟨1,[],U (4*(k+1))⟩ =
      some ⟨1,[],U (5*(k+1)+2)⟩ := by
  have h0 := drainPure k 0
  simp only [Nat.add_zero,show U 0=[] by rfl,List.nil_append] at h0
  have h1 := finish0 (5*k+4)
  rw [show 5*k+4+1=5*(k+1) by omega,
    show 5*k+4+3=5*(k+1)+2 by omega] at h1
  exact join0 h0 h1

theorem epoch2 (k : Nat) :
    run0 table (pureCost k 2+10) ⟨1,[],U (4*(k+1)+2)⟩ =
      some ⟨1,[],U (5*(k+1)+5)⟩ :=
  join0 (drainPure k 2) (finish2 (5*(k+1)))

theorem epoch3 (k : Nat) :
    run0 table (pureCost k 3+25) ⟨1,[],U (4*(k+1)+3)⟩ =
      some ⟨1,[],U (5*(k+1)+7)⟩ :=
  join0 (drainPure k 3) (finish3 (5*(k+1)))

theorem finalQuery (k : Nat) :
    run0 table (pureCost k 1+2) ⟨1,[],U (4*(k+1)+1)⟩ =
      some ⟨5,[false,false,true],U (5*(k+1))⟩ :=
  join0 (drainPure k 1) (finish1 (5*(k+1)))

theorem entry : run0 table 17 (project start) = some ⟨1,[],U 6⟩ := by decide +kernel

/-- Exact primitive clock; the proof uses the genuine source zipper
    and does not evaluate 1.4 million primitive transitions. -/
theorem query : run0 table 1402506 (project start) = some ⟨5,[false,false,true],U 895⟩ := by
  have h := entry
  have h := join0 h (epoch2 0)
  have h := join0 h (epoch2 1)
  have h := join0 h (epoch3 2)
  have h := join0 h (epoch2 4)
  have h := join0 h (epoch2 6)
  have h := join0 h (epoch0 9)
  have h := join0 h (epoch0 12)
  have h := join0 h (epoch3 15)
  have h := join0 h (epoch3 20)
  have h := join0 h (epoch0 27)
  have h := join0 h (epoch2 34)
  have h := join0 h (epoch0 44)
  have h := join0 h (epoch3 55)
  have h := join0 h (epoch3 70)
  have h := join0 h (epoch2 89)
  have h := join0 h (epoch3 112)
  have h := join0 h (epoch0 142)
  have h := join0 h (finalQuery 178)
  exact h

def witness : Machine := fun s => (table s).bind id
theorem witness_compatible : compatible table witness := by
  intro s t ht
  simp only [witness,ht,Option.bind_some,id_eq]

theorem witness_halts : HaltsAfter witness 1402506 := by
  have hz : (zrun table 1402506 start).map project =
      some ⟨5,[false,false,true],U 895⟩ := (run_project table 1402506 start).trans query
  cases h : zrun table 1402506 start with
  | none => simp [h] at hz
  | some z =>
    have hq : project z = ⟨5,[false,false,true],U 895⟩ := by
      simpa only [h,Option.map_some,Option.some.injEq] using hz
    have H := zrun_sound table witness witness_compatible _ start z h
    rw [start_embed] at H
    have hread : readSlot (embed z) = (5,false) := by
      rw [read_embed]
      have hq1 := congrArg Z0.q hq
      have hl := congrArg Z0.l hq
      change z.q=5 at hq1
      change z.l=[false,false,true] at hl
      rw [hq1,hl]; rfl
    constructor
    · rw [H]; rfl
    · rw [run_append,H,Option.bind_some]
      change rawStep witness (embed z) = none
      rw [rawStep,hread]; rfl

theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide
theorem lower : ¬ WeightedBound 1402506 witness := by
  intro hb
  have h := hb 1402506 0 witness_halts witness_delay
  omega

#print axioms drainMark
#print axioms drainMany
#print axioms query
#print axioms witness_halts
#print axioms lower
end BB6.Agent42Raw40A1LEE01RA323

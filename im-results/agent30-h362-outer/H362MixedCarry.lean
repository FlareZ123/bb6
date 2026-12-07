import H362ShortCarry
set_option maxHeartbeats 0
namespace BB6.Agent30H362
open BB6Coverage Agent31Pump

theorem short1Carry (c : Nat) (T R : Bits) :
    run0 table (2*c+3)
      (D0 (false::(p c ++ true::false::false::T)) R) =
      some (D0 (false::T) (q c ++ false::false::true::R)) := by
  cases c with
  | zero => exact d0Triple (false::T) R
  | succ c =>
    have h1 := d0Triple (p c ++ true::false::false::T) R
    have h2 := d0Sweep c (true::false::false::T) (false::false::true::R)
    have h3 := d0Pair (false::T) (q c ++ false::false::true::R)
    have H := join0 (join0 h1 h2) h3
    rw [show 3+2*c+2=2*(c+1)+3 by omega] at H
    exact H

abbrev ShortRecord := Nat × Bool
def mixedRecord (r : ShortRecord) (T : Bits) : Bits :=
  if r.2 then p r.1 ++ true::true::true::false::false::T
  else p r.1 ++ true::false::false::T
def mixedRecords : List ShortRecord → Bits → Bits
  | [], T => T
  | r::rs, T => mixedRecord r (mixedRecords rs T)
def mixedPush (r : ShortRecord) (R : Bits) : Bits :=
  if r.2 then q (r.1+2) ++ true::R
  else q r.1 ++ false::false::true::R
def mixedOutput : List ShortRecord → Bits → Bits
  | [], R => R
  | r::rs, R => mixedOutput rs (mixedPush r R)
def mixedClock (r : ShortRecord) : Nat :=
  if r.2 then 6*r.1+9 else 2*r.1+3
def mixedCost : List ShortRecord → Nat
  | [] => 0
  | r::rs => mixedClock r+mixedCost rs

theorem mixedOne (r : ShortRecord) (T R : Bits) :
    run0 table (mixedClock r) (D0 (false::mixedRecord r T) R) =
      some (D0 (false::T) (mixedPush r R)) := by
  obtain ⟨c,b⟩ := r
  cases b
  · exact short1Carry c T R
  · exact short3Carry c T R

/-- Single arbitrary-tail, counted left-to-right-stack transducer for any
    interleaving of one-one and three-one short records. -/
theorem mixedShortChain (rs : List ShortRecord) (T R : Bits) :
    run0 table (mixedCost rs) (D0 (false::mixedRecords rs T) R) =
      some (D0 (false::T) (mixedOutput rs R)) := by
  induction rs generalizing R with
  | nil => rfl
  | cons r rs ih =>
    exact join0 (mixedOne r (mixedRecords rs T) R)
      (ih (mixedPush r R))
#print axioms short1Carry
#print axioms mixedShortChain
end BB6.Agent30H362

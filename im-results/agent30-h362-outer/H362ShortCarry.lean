import H362Outer
set_option maxHeartbeats 0
namespace BB6.Agent30H362
open BB6Coverage Agent31Pump

/-- A three-one block does not require the four-one guard of bridge. It
    produces a pending alternating block and a single right-hand one. -/
theorem short3Bridge (c : Nat) (T R : Bits) :
    run0 table (4*c+5) (D0 (false::(p c ++ true::true::true::T)) R) =
      some (D0 (p (c+1) ++ true::T) (true::R)) := by
  have h1 := zeroLead c (true::T) R
  have h2 := d1Sweep c (true::T) (false::false::true::R)
  have h3 := d1Zeros (p c ++ true::T) (true::R)
  have H := join0 (join0 h1 h2) h3
  rw [show 2*c+3+2*c+2=4*c+5 by omega] at H
  exact H

/-- Skip a short odd record followed by a double-zero delimiter, with
    arbitrary left and right contexts. No terminal query is encountered. -/
theorem short3Carry (c : Nat) (T R : Bits) :
    run0 table (6*c+9)
      (D0 (false::(p c ++ true::true::true::false::false::T)) R) =
      some (D0 (false::T) (q (c+2) ++ true::R)) := by
  have h1 := short3Bridge c (false::false::T) R
  have h2 := d0Sweep (c+1) (true::false::false::T) (true::R)
  have h3 := d0Pair (false::T) (q (c+1) ++ true::R)
  have H := join0 (join0 h1 h2) h3
  rw [show 4*c+5+2*(c+1)+2=6*c+9 by omega] at H
  exact H

def shortRecords : List Nat → Bits → Bits
  | [], T => T
  | c::cs, T => p c ++ true::true::true::false::false::shortRecords cs T

def shortOutput : List Nat → Bits → Bits
  | [], R => R
  | c::cs, R => shortOutput cs (q (c+2) ++ true::R)

def shortCost : List Nat → Nat
  | [] => 0
  | c::cs => 6*c+9+shortCost cs

/-- Unbounded chain of short three-one records: a single leftward pass,
    carrying an exact right stack and an additive clock. -/
theorem short3Chain (cs : List Nat) (T R : Bits) :
    run0 table (shortCost cs) (D0 (false::shortRecords cs T) R) =
      some (D0 (false::T) (shortOutput cs R)) := by
  induction cs generalizing R with
  | nil => rfl
  | cons c cs ih =>
    exact join0 (short3Carry c (shortRecords cs T) R)
      (ih (q (c+2) ++ true::R))

#print axioms short3Bridge
#print axioms short3Carry
#print axioms short3Chain
end BB6.Agent30H362

import Raw54SymbolicSweep

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.SymbolicSweep.Bank
open BB6Coverage BB6.Agent13BlankDelay

/-- The 12 slots are A0,A1,...,F0,F1. A code 12*w+6*r+q
    is an ordinary instruction; 24 represents an unassigned slot. -/
def decode (codes : List Nat) : PartialMachine := fun s =>
  let a := codes[2*s.1.val + s.2.toNat]?.getD 24
  if a < 24 then some (some ⟨decide (12 ≤ a), decide (6 ≤ a%12), ⟨a%6,Nat.mod_lt _ (by decide)⟩⟩) else none

structure Record where
  codes : List Nat
  cert : Certificate
  deriving DecidableEq, Repr

def Record.check (r : Record) : Bool := r.cert.check (decode r.codes)

theorem Record.never (r : Record) (h : r.check = true) :
    ∀ m, compatible (decode r.codes) m → NeverHalts m :=
  r.cert.never (decode r.codes) h

theorem Record.cover (r : Record) (h : r.check = true) (B : Nat) :
    Cover (WeightedBound B) (decode r.codes) :=
  r.cert.cover (decode r.codes) h B

theorem bank_never (xs : List Record) (h : xs.all Record.check = true) :
    ∀ r ∈ xs, ∀ m, compatible (decode r.codes) m → NeverHalts m := by
  intro r hr
  exact r.never (List.all_eq_true.mp h r hr)

theorem bank_cover (xs : List Record) (h : xs.all Record.check = true) (B : Nat) :
    ∀ r ∈ xs, Cover (WeightedBound B) (decode r.codes) := by
  intro r hr
  exact r.cover (List.all_eq_true.mp h r hr) B

#print axioms bank_never
#print axioms bank_cover
end BB6Coverage.SymbolicSweep.Bank

import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38H361Gateway
open BB6Coverage BB6Coverage.Agent31Pump

-- Canonical H361. F1 is the only undefined row.
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, false, 4⟩)
  | 1, false => some (some ⟨true, false, 2⟩)
  | 1, true => some (some ⟨false, true, 0⟩)
  | 2, false => some (some ⟨true, false, 3⟩)
  | 2, true => some (some ⟨false, true, 2⟩)
  | 3, false => some (some ⟨true, false, 4⟩)
  | 3, true => some (some ⟨true, false, 5⟩)
  | 4, false => some (some ⟨true, false, 0⟩)
  | 4, true => some (some ⟨false, false, 2⟩)
  | 5, false => some (some ⟨false, false, 0⟩)
  | _, _ => none

def bits (s : String) : List Bool := s.toList.map (· == '1')

-- L includes the scanned bit. Arbitrary deeper tail X is not read.
def gateway (X : List Bool) : Z0 :=
  ⟨2, bits "000000001" ++ X, bits "01001100101"⟩

def stopped (X : List Bool) : Z0 :=
  ⟨5, true :: X, bits "1100101001100101001100101"⟩

theorem gateway_exact (X : List Bool) :
    run0 table 158 (gateway X) = some (stopped X) := by
  rfl

theorem gateway_hole (X : List Bool) :
    run0 table 159 (gateway X) = none := by
  rfl

#print axioms gateway_exact
#print axioms gateway_hole
end BB6.Agent38H361Gateway

import CrossingGenerate
import CrossingFixedLeft

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent19Raw40E1ID1468
open BB6Coverage Agent42Crossing

/-- The last outstanding discovery leaf of Raw40 A1=1RE/E1=0LE:
    1RB1RE_1RC1RC_0RD0RA_1LD1LA_1RF0LE_1RB---.
    The only unassigned slot is F1. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | _,_ => none

/-- Start in A at head -88. A sixteen-round return takes 10332 moves,
    shifts the head by -32 and inserts 8 and 2 normal five-cell blocks
    in the two separated periodic regions. Exact crossing scripts and
    the symbolic word normalization, rather than simulation extrapolation,
    certify the recurrence for all repetition counts. -/
def cert : Certificate := witness table 13616 10332 [(11,51), (130,140)]

theorem checkedCert : FixedLeft.checked table cert 13616 (-88) := by
  decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  FixedLeft.never table cert 13616 (-88) checkedCert m hm

#print axioms checkedCert
#print axioms never
end BB6Coverage.Agent19Raw40E1ID1468

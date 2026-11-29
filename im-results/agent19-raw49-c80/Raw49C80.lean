import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact one-hole child C80 from the Raw49 transfer bank.
    The only undefined instruction is A1. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,2⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,4⟩)

def prefix : List Bool := [false,false,false,false,false,true,true,true]
def block : List Bool := [false,false,true,true]

/-- A1 is the unique undefined entry of the exact C80 partial table. -/
theorem onlyHole (s : Fin 6 × Bool) : table s = none ↔ s = (0,true) := by decide

/-- At the recurrent A/0 checkpoint, the left stack is [0,1] and
    the right stack is 00000111 followed by n copies of 0011. -/
def family (n : Nat) : Z0 :=
  ⟨0, [false,true], prefix ++ rep block n⟩

/-- The authentic blank orbit reaches the base of the pump after 40 moves. -/
theorem entry : run0 table 40 ⟨0,[],[]⟩ = some (family 0) := by rfl

/-- The 84-step family recurrence is a definitional finite computation,
    uniform over every repetition count n; the repeated suffix remains
    symbolic during reduction. The arbitrary-tail form is exported separately. -/
theorem growth (n : Nat) :
    run0 table 84 (family n) = some (family (n+1)) := by rfl

/-- Every completion of the A1 hole is nonhalting: the certified orbit
    never reads A1 and has recurrent checkpoints at times 40+84*n. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 40 (fun _ => 84) entry
    (by intro n; omega) growth m hm

#print axioms onlyHole
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent19Raw49C80

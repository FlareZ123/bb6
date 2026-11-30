import Raw46Ternary
import Raw46Late0
import Raw46Late1
import Raw46Late2
import Raw46Late3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw46HardLE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit BB6.Agent50TNFPilot
abbrev ternary := BB6.Agent12Raw46.Ternary.pLE
abbrev safeTernary := BB6.Agent12Raw46.Ternary.safeLE
abbrev late0 := BB6.Agent12Raw46.Late0.p
abbrev safe0 := BB6.Agent12Raw46.Late0.safe
abbrev late1 := BB6.Agent12Raw46.Late1.p
abbrev safe1 := BB6.Agent12Raw46.Late1.safe
abbrev late2 := BB6.Agent12Raw46.Late2.p
abbrev safe2 := BB6.Agent12Raw46.Late2.safe
abbrev late3 := BB6.Agent12Raw46.Late3.p
abbrev safe3 := BB6.Agent12Raw46.Late3.safe
/-- Exact leaf 1RB0RE1RC0RF0RD1LE1LD0LC1RA0LE0LD---. -/
def shortLate : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | _,_ => none
theorem shortLateNoHalt : weightedTNFNoAssignedHalt shortLate := by
  intro x
  rcases x with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b <;> decide +kernel
theorem shortLateSafe (m : Machine) (hm : compatible shortLate m) : WeightedBound 120000 m :=
  (certifiedZip 120000 shortLate (.last 1559 (5,true)) (by decide +kernel) shortLateNoHalt (by decide +kernel)).sound m hm
#print axioms shortLateSafe
/-- Exact leaf 1RB0LF1RC---0RD1LE1LD0LC1RF1RA0LA0RE. -/
def longCycle : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none
theorem longCycleNoHalt : weightedTNFNoAssignedHalt longCycle := by
  intro x
  rcases x with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b <;> decide +kernel
theorem longCycleSafe (m : Machine) (hm : compatible longCycle m) : WeightedBound 120000 m :=
  (certifiedZip 120000 longCycle (.cycle 1859 387 false (-7)) (by decide +kernel) longCycleNoHalt (by decide +kernel)).sound m hm
#print axioms longCycleSafe
end BB6Generated.Raw46HardLE

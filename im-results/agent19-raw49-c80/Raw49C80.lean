import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact C80 / leaf 800358 partial transition table. A1 is deliberately
    undefined; all other eleven entries are fixed. -/
def table : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => none
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,5⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,2⟩)
  | (4,false) => some (some ⟨true,true,0⟩)
  | (4,true) => some (some ⟨false,false,4⟩)
  | (5,false) => some (some ⟨false,true,2⟩)
  | (5,true) => some (some ⟨false,true,4⟩)

def prefixA : List Bool := [false,false,false,false,false,true,true,true]
def prefixB : List Bool := [false,false,false,false,false,false,false,false,true,true]
def block : List Bool := [false,false,true,true]

def counter1 : List Bool := [false,false,false,false,false,true,true,true]
def counter2 : List Bool := [false,false,false,false,false,false,false,false,true,true,true]
def counter3 : List Bool := [false,false,false,false,false,true,true,true,true,true,true]
def counter4 : List Bool := [false,false,false,false,false,false,false,false,false,false,false,true,true,true]
def counter5 : List Bool := [false,false,false,false,false,true,true,true,false,false,false,true,true,true]
def counter6 : List Bool := [false,false,false,false,false,false,false,false,true,true,true,true,true,true]
def counter7 : List Bool := [false,false,false,false,false,true,true,true,true,true,true,true,true]

/-- The exact blank-tape entry at 40 steps. -/
theorem entry40 :
    run0 table 40 ⟨0, [], []⟩ = some ⟨0, [false,true], prefixA⟩ := by rfl

/-- After the first counter increment and 34-step prefix rewrite, the
    machine reaches the first stable A-phase configuration. -/
theorem entryA1 :
    run0 table 158 ⟨0, [], []⟩ =
      some ⟨0, [false,true], prefixA ++ block ++ counter1⟩ := by rfl

/-- Exact 34-step suffix-parametric B-to-A rewrite. -/
theorem shortMacro (X : List Bool) :
    run0 table 34 ⟨0, [false,true], prefixB ++ X⟩ =
      some ⟨0, [false,true], prefixA ++ block ++ X⟩ := by rfl

/-- Finite long-phase samples. Their observed cost is
    18*n + 84 + 8*trailingOnes(n); the universal counter lemma is open. -/
theorem longMacro1 :
    run0 table 110 ⟨0, [false,true], prefixA ++ block ++ counter1⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ counter2⟩ := by rfl

theorem longMacro2 :
    run0 table 120 ⟨0, [false,true], prefixA ++ block ++ block ++ counter2⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ counter3⟩ := by rfl

theorem longMacro3 :
    run0 table 154 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ counter3⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ counter4⟩ := by rfl

theorem longMacro4 :
    run0 table 156 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ counter4⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ counter5⟩ := by rfl

theorem longMacro5 :
    run0 table 182 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ block ++ counter5⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ block ++ counter6⟩ := by rfl

theorem longMacro6 :
    run0 table 192 ⟨0, [false,true], prefixA ++ block ++ block ++ block ++ block ++ block ++ block ++ counter6⟩ =
      some ⟨0, [false,true], prefixB ++ block ++ block ++ block ++ block ++ block ++ block ++ counter7⟩ := by rfl

/-- The exact table has A1 as its unique undefined entry. -/
theorem onlyHole (s : Fin 6 × Bool) :
    table s = none ↔ s = (0,true) := by decide

/-- The C80 table refines the exact Raw49 seven-hole parent. -/
def raw49Parent : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => none
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => none
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => none
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,2⟩)
  | (4,false) => none
  | (4,true) => none
  | (5,false) => none
  | (5,true) => none

theorem extendsParent :
    ∀ s, raw49Parent s = none ∨ raw49Parent s = table s := by decide

#print axioms entry40
#print axioms entryA1
#print axioms shortMacro
#print axioms longMacro1
#print axioms longMacro2
#print axioms longMacro3
#print axioms longMacro4
#print axioms longMacro5
#print axioms longMacro6
#print axioms onlyHole
#print axioms extendsParent
end BB6.Agent19Raw49C80

import Raw44Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent16Raw44Depth2
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6Coverage.Agent10ZipAudit

def branch (first : Transition) (secondSlot : Slot) (second : Transition) : PartialMachine :=
  refine (BB6.Agent16Raw44Top.child first) secondSlot second

-- B1=0LA; second queried slot (2, true); second action 0RB.
def cycle_b1_00_s21_06_table : PartialMachine := branch (some ⟨false, false, 0⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_00_s21_06 (m : Machine) (hm : compatible cycle_b1_00_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_00_s21_06_table 8 11 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_00_s21_06

-- B1=0LA; second queried slot (2, true); second action 0LC.
def cycle_b1_00_s21_08_table : PartialMachine := branch (some ⟨false, false, 0⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_00_s21_08 (m : Machine) (hm : compatible cycle_b1_00_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_00_s21_08_table 13 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_00_s21_08

-- B1=0LA; second queried slot (2, true); second action 1LC.
def cycle_b1_00_s21_09_table : PartialMachine := branch (some ⟨false, false, 0⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_00_s21_09 (m : Machine) (hm : compatible cycle_b1_00_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_00_s21_09_table 10 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_00_s21_09

-- B1=0LA; second queried slot (2, true); second action 0LD.
def cycle_b1_00_s21_12_table : PartialMachine := branch (some ⟨false, false, 0⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_00_s21_12 (m : Machine) (hm : compatible cycle_b1_00_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_00_s21_12_table 5 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_00_s21_12

-- B1=0LA; second queried slot (2, true); second action 1LD.
def cycle_b1_00_s21_13_table : PartialMachine := branch (some ⟨false, false, 0⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_00_s21_13 (m : Machine) (hm : compatible cycle_b1_00_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_00_s21_13_table 5 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_00_s21_13

-- B1=1LA; second queried slot (0, true); second action 1LA.
def cycle_b1_01_s01_01_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨true, false, 0⟩)
theorem cycle_b1_01_s01_01 (m : Machine) (hm : compatible cycle_b1_01_s01_01_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_01_table 7 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_01

-- B1=1LA; second queried slot (0, true); second action 0RA.
def cycle_b1_01_s01_02_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨false, true, 0⟩)
theorem cycle_b1_01_s01_02 (m : Machine) (hm : compatible cycle_b1_01_s01_02_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_02_table 0 14 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_02

-- B1=1LA; second queried slot (0, true); second action 1RA.
def cycle_b1_01_s01_03_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨true, true, 0⟩)
theorem cycle_b1_01_s01_03 (m : Machine) (hm : compatible cycle_b1_01_s01_03_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_03_table 8 12 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_03

-- B1=1LA; second queried slot (0, true); second action 0RB.
def cycle_b1_01_s01_06_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_01_s01_06 (m : Machine) (hm : compatible cycle_b1_01_s01_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_06_table 6 4 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_06

-- B1=1LA; second queried slot (0, true); second action 1RB.
def cycle_b1_01_s01_07_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_01_s01_07 (m : Machine) (hm : compatible cycle_b1_01_s01_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_07_table 8 2 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_07

-- B1=1LA; second queried slot (0, true); second action 0LC.
def cycle_b1_01_s01_08_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_01_s01_08 (m : Machine) (hm : compatible cycle_b1_01_s01_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_08_table 11 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_08

-- B1=1LA; second queried slot (0, true); second action 0LD.
def cycle_b1_01_s01_12_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_01_s01_12 (m : Machine) (hm : compatible cycle_b1_01_s01_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_12_table 10 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_12

-- B1=1LA; second queried slot (0, true); second action 1LD.
def cycle_b1_01_s01_13_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_01_s01_13 (m : Machine) (hm : compatible cycle_b1_01_s01_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_13_table 10 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_13

-- B1=1LA; second queried slot (0, true); second action 1RD.
def cycle_b1_01_s01_15_table : PartialMachine := branch (some ⟨true, false, 0⟩) (0, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_01_s01_15 (m : Machine) (hm : compatible cycle_b1_01_s01_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_01_s01_15_table 5 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_01_s01_15

-- B1=0RA; second queried slot (0, true); second action 1LA.
def cycle_b1_02_s01_01_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨true, false, 0⟩)
theorem cycle_b1_02_s01_01 (m : Machine) (hm : compatible cycle_b1_02_s01_01_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_01_table 0 16 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_01

-- B1=0RA; second queried slot (0, true); second action 0RA.
def cycle_b1_02_s01_02_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨false, true, 0⟩)
theorem cycle_b1_02_s01_02 (m : Machine) (hm : compatible cycle_b1_02_s01_02_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_02_table 0 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_02

-- B1=0RA; second queried slot (0, true); second action 1RA.
def cycle_b1_02_s01_03_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨true, true, 0⟩)
theorem cycle_b1_02_s01_03 (m : Machine) (hm : compatible cycle_b1_02_s01_03_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_03_table 0 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_03

-- B1=0RA; second queried slot (0, true); second action 1RB.
def cycle_b1_02_s01_07_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_02_s01_07 (m : Machine) (hm : compatible cycle_b1_02_s01_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_07

-- B1=0RA; second queried slot (0, true); second action 0LC.
def cycle_b1_02_s01_08_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_02_s01_08 (m : Machine) (hm : compatible cycle_b1_02_s01_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_08_table 9 1 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_08

-- B1=0RA; second queried slot (0, true); second action 0LD.
def cycle_b1_02_s01_12_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_02_s01_12 (m : Machine) (hm : compatible cycle_b1_02_s01_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_12_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_12

-- B1=0RA; second queried slot (0, true); second action 1LD.
def cycle_b1_02_s01_13_table : PartialMachine := branch (some ⟨false, true, 0⟩) (0, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_02_s01_13 (m : Machine) (hm : compatible cycle_b1_02_s01_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_02_s01_13_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_02_s01_13

-- B1=1RA; second queried slot (0, true); second action 1LA.
def cycle_b1_03_s01_01_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨true, false, 0⟩)
theorem cycle_b1_03_s01_01 (m : Machine) (hm : compatible cycle_b1_03_s01_01_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_01_table 7 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_01

-- B1=1RA; second queried slot (0, true); second action 0RA.
def cycle_b1_03_s01_02_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨false, true, 0⟩)
theorem cycle_b1_03_s01_02 (m : Machine) (hm : compatible cycle_b1_03_s01_02_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_02_table 0 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_02

-- B1=1RA; second queried slot (0, true); second action 1RA.
def cycle_b1_03_s01_03_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨true, true, 0⟩)
theorem cycle_b1_03_s01_03 (m : Machine) (hm : compatible cycle_b1_03_s01_03_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_03_table 0 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_03

-- B1=1RA; second queried slot (0, true); second action 0LB.
def cycle_b1_03_s01_04_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_03_s01_04 (m : Machine) (hm : compatible cycle_b1_03_s01_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_04_table 0 13 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_04

-- B1=1RA; second queried slot (0, true); second action 1LB.
def cycle_b1_03_s01_05_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_03_s01_05 (m : Machine) (hm : compatible cycle_b1_03_s01_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_05_table 6 2 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_05

-- B1=1RA; second queried slot (0, true); second action 1RB.
def cycle_b1_03_s01_07_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_03_s01_07 (m : Machine) (hm : compatible cycle_b1_03_s01_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_07

-- B1=1RA; second queried slot (0, true); second action 1RD.
def cycle_b1_03_s01_15_table : PartialMachine := branch (some ⟨true, true, 0⟩) (0, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_03_s01_15 (m : Machine) (hm : compatible cycle_b1_03_s01_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_03_s01_15_table 8 7 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_03_s01_15

-- B1=0LB; second queried slot (2, true); second action 0LB.
def cycle_b1_04_s21_04_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_04_s21_04 (m : Machine) (hm : compatible cycle_b1_04_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_04_table 13 8 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_04

-- B1=0LB; second queried slot (2, true); second action 1LB.
def cycle_b1_04_s21_05_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_04_s21_05 (m : Machine) (hm : compatible cycle_b1_04_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_05_table 6 15 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_05

-- B1=0LB; second queried slot (2, true); second action 0RB.
def cycle_b1_04_s21_06_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_04_s21_06 (m : Machine) (hm : compatible cycle_b1_04_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_06_table 9 13 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_06

-- B1=0LB; second queried slot (2, true); second action 1RB.
def cycle_b1_04_s21_07_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_04_s21_07 (m : Machine) (hm : compatible cycle_b1_04_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_07_table 13 10 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_07

-- B1=0LB; second queried slot (2, true); second action 0LC.
def cycle_b1_04_s21_08_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_04_s21_08 (m : Machine) (hm : compatible cycle_b1_04_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_08_table 15 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_08

-- B1=0LB; second queried slot (2, true); second action 1LC.
def cycle_b1_04_s21_09_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_04_s21_09 (m : Machine) (hm : compatible cycle_b1_04_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_09_table 12 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_09

-- B1=0LB; second queried slot (2, true); second action 1RC.
def cycle_b1_04_s21_11_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, true, 2⟩)
theorem cycle_b1_04_s21_11 (m : Machine) (hm : compatible cycle_b1_04_s21_11_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_11_table 63 42 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_11

-- B1=0LB; second queried slot (2, true); second action 0LD.
def cycle_b1_04_s21_12_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_04_s21_12 (m : Machine) (hm : compatible cycle_b1_04_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_12_table 5 7 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_12

-- B1=0LB; second queried slot (2, true); second action 1LD.
def cycle_b1_04_s21_13_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_04_s21_13 (m : Machine) (hm : compatible cycle_b1_04_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_13_table 5 7 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_13

-- B1=0LB; second queried slot (2, true); second action 0RD.
def cycle_b1_04_s21_14_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨false, true, 3⟩)
theorem cycle_b1_04_s21_14 (m : Machine) (hm : compatible cycle_b1_04_s21_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_14_table 79 48 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_14

-- B1=0LB; second queried slot (2, true); second action 1RD.
def cycle_b1_04_s21_15_table : PartialMachine := branch (some ⟨false, false, 1⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_04_s21_15 (m : Machine) (hm : compatible cycle_b1_04_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_04_s21_15_table 14 10 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_04_s21_15

-- B1=1LB; second queried slot (2, true); second action 0LB.
def cycle_b1_05_s21_04_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_05_s21_04 (m : Machine) (hm : compatible cycle_b1_05_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_04_table 6 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_04

-- B1=1LB; second queried slot (2, true); second action 1LB.
def cycle_b1_05_s21_05_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_05_s21_05 (m : Machine) (hm : compatible cycle_b1_05_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_05_table 6 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_05

-- B1=1LB; second queried slot (2, true); second action 0RB.
def cycle_b1_05_s21_06_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_05_s21_06 (m : Machine) (hm : compatible cycle_b1_05_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_06_table 10 13 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_06

-- B1=1LB; second queried slot (2, true); second action 1RB.
def cycle_b1_05_s21_07_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_05_s21_07 (m : Machine) (hm : compatible cycle_b1_05_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_07_table 6 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_07

-- B1=1LB; second queried slot (2, true); second action 0LC.
def cycle_b1_05_s21_08_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_05_s21_08 (m : Machine) (hm : compatible cycle_b1_05_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_08_table 11 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_08

-- B1=1LB; second queried slot (2, true); second action 1LC.
def cycle_b1_05_s21_09_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_05_s21_09 (m : Machine) (hm : compatible cycle_b1_05_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_09_table 7 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_09

-- B1=1LB; second queried slot (2, true); second action 0LD.
def cycle_b1_05_s21_12_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_05_s21_12 (m : Machine) (hm : compatible cycle_b1_05_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_12_table 7 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_12

-- B1=1LB; second queried slot (2, true); second action 1LD.
def cycle_b1_05_s21_13_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_05_s21_13 (m : Machine) (hm : compatible cycle_b1_05_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_13_table 7 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_13

-- B1=1LB; second queried slot (2, true); second action 1RD.
def cycle_b1_05_s21_15_table : PartialMachine := branch (some ⟨true, false, 1⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_05_s21_15 (m : Machine) (hm : compatible cycle_b1_05_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_05_s21_15_table 6 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_05_s21_15

-- B1=0RB; second queried slot (2, true); second action 0LB.
def cycle_b1_06_s21_04_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_06_s21_04 (m : Machine) (hm : compatible cycle_b1_06_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_04_table 9 14 true (3) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_04

-- B1=0RB; second queried slot (2, true); second action 1LB.
def cycle_b1_06_s21_05_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_06_s21_05 (m : Machine) (hm : compatible cycle_b1_06_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_05_table 6 11 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_05

-- B1=0RB; second queried slot (2, true); second action 0RB.
def cycle_b1_06_s21_06_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_06_s21_06 (m : Machine) (hm : compatible cycle_b1_06_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_06_table 8 9 true (2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_06

-- B1=0RB; second queried slot (2, true); second action 1RB.
def cycle_b1_06_s21_07_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_06_s21_07 (m : Machine) (hm : compatible cycle_b1_06_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_07_table 8 9 true (2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_07

-- B1=0RB; second queried slot (2, true); second action 0LC.
def cycle_b1_06_s21_08_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_06_s21_08 (m : Machine) (hm : compatible cycle_b1_06_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_08_table 19 1 false (3) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_08

-- B1=0RB; second queried slot (2, true); second action 1LC.
def cycle_b1_06_s21_09_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_06_s21_09 (m : Machine) (hm : compatible cycle_b1_06_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_09_table 14 5 false (4) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_09

-- B1=0RB; second queried slot (2, true); second action 1RC.
def cycle_b1_06_s21_11_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, true, 2⟩)
theorem cycle_b1_06_s21_11 (m : Machine) (hm : compatible cycle_b1_06_s21_11_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_11_table 2 17 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_11

-- B1=0RB; second queried slot (2, true); second action 0LD.
def cycle_b1_06_s21_12_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_06_s21_12 (m : Machine) (hm : compatible cycle_b1_06_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_12_table 14 3 false (4) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_12

-- B1=0RB; second queried slot (2, true); second action 1LD.
def cycle_b1_06_s21_13_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_06_s21_13 (m : Machine) (hm : compatible cycle_b1_06_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_13_table 14 3 false (4) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_13

-- B1=0RB; second queried slot (2, true); second action 0RD.
def cycle_b1_06_s21_14_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨false, true, 3⟩)
theorem cycle_b1_06_s21_14 (m : Machine) (hm : compatible cycle_b1_06_s21_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_14_table 3 20 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_14

-- B1=0RB; second queried slot (2, true); second action 1RD.
def cycle_b1_06_s21_15_table : PartialMachine := branch (some ⟨false, true, 1⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_06_s21_15 (m : Machine) (hm : compatible cycle_b1_06_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_06_s21_15_table 7 11 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_06_s21_15

-- B1=1LC; second queried slot (2, true); second action 0LB.
def cycle_b1_09_s21_04_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_09_s21_04 (m : Machine) (hm : compatible cycle_b1_09_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_04_table 6 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_04

-- B1=1LC; second queried slot (2, true); second action 1LB.
def cycle_b1_09_s21_05_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_09_s21_05 (m : Machine) (hm : compatible cycle_b1_09_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_05_table 6 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_05

-- B1=1LC; second queried slot (2, true); second action 0RB.
def cycle_b1_09_s21_06_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_09_s21_06 (m : Machine) (hm : compatible cycle_b1_09_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_06_table 13 17 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_06

-- B1=1LC; second queried slot (2, true); second action 1RB.
def cycle_b1_09_s21_07_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_09_s21_07 (m : Machine) (hm : compatible cycle_b1_09_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_07_table 10 2 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_07

-- B1=1LC; second queried slot (2, true); second action 0LC.
def cycle_b1_09_s21_08_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_09_s21_08 (m : Machine) (hm : compatible cycle_b1_09_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_08_table 13 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_08

-- B1=1LC; second queried slot (2, true); second action 1LC.
def cycle_b1_09_s21_09_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_09_s21_09 (m : Machine) (hm : compatible cycle_b1_09_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_09_table 7 5 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_09

-- B1=1LC; second queried slot (2, true); second action 1RC.
def cycle_b1_09_s21_11_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, true, 2⟩)
theorem cycle_b1_09_s21_11 (m : Machine) (hm : compatible cycle_b1_09_s21_11_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_11_table 10 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_11

-- B1=1LC; second queried slot (2, true); second action 0LD.
def cycle_b1_09_s21_12_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_09_s21_12 (m : Machine) (hm : compatible cycle_b1_09_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_12_table 8 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_12

-- B1=1LC; second queried slot (2, true); second action 1LD.
def cycle_b1_09_s21_13_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_09_s21_13 (m : Machine) (hm : compatible cycle_b1_09_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_13_table 8 3 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_13

-- B1=1LC; second queried slot (2, true); second action 0RD.
def cycle_b1_09_s21_14_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨false, true, 3⟩)
theorem cycle_b1_09_s21_14 (m : Machine) (hm : compatible cycle_b1_09_s21_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_14_table 8 17 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_14

-- B1=1LC; second queried slot (2, true); second action 1RD.
def cycle_b1_09_s21_15_table : PartialMachine := branch (some ⟨true, false, 2⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_09_s21_15 (m : Machine) (hm : compatible cycle_b1_09_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_09_s21_15_table 5 9 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_09_s21_15

-- B1=1RC; second queried slot (2, true); second action 0LB.
def cycle_b1_11_s21_04_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_11_s21_04 (m : Machine) (hm : compatible cycle_b1_11_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_04_table 2 17 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_04

-- B1=1RC; second queried slot (2, true); second action 1LB.
def cycle_b1_11_s21_05_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_11_s21_05 (m : Machine) (hm : compatible cycle_b1_11_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_05_table 6 2 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_05

-- B1=1RC; second queried slot (2, true); second action 0RB.
def cycle_b1_11_s21_06_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_11_s21_06 (m : Machine) (hm : compatible cycle_b1_11_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_06_table 7 9 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_06

-- B1=1RC; second queried slot (2, true); second action 1RB.
def cycle_b1_11_s21_07_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_11_s21_07 (m : Machine) (hm : compatible cycle_b1_11_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_07

-- B1=1RC; second queried slot (2, true); second action 0LC.
def cycle_b1_11_s21_08_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_11_s21_08 (m : Machine) (hm : compatible cycle_b1_11_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_08_table 10 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_08

-- B1=1RC; second queried slot (2, true); second action 1LC.
def cycle_b1_11_s21_09_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_11_s21_09 (m : Machine) (hm : compatible cycle_b1_11_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_09_table 7 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_09

-- B1=1RC; second queried slot (2, true); second action 1RC.
def cycle_b1_11_s21_11_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, true, 2⟩)
theorem cycle_b1_11_s21_11 (m : Machine) (hm : compatible cycle_b1_11_s21_11_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_11_table 2 8 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_11

-- B1=1RC; second queried slot (2, true); second action 0LD.
def cycle_b1_11_s21_12_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_11_s21_12 (m : Machine) (hm : compatible cycle_b1_11_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_12_table 7 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_12

-- B1=1RC; second queried slot (2, true); second action 1LD.
def cycle_b1_11_s21_13_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_11_s21_13 (m : Machine) (hm : compatible cycle_b1_11_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_13_table 7 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_13

-- B1=1RC; second queried slot (2, true); second action 0RD.
def cycle_b1_11_s21_14_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨false, true, 3⟩)
theorem cycle_b1_11_s21_14 (m : Machine) (hm : compatible cycle_b1_11_s21_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_14_table 3 11 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_14

-- B1=1RC; second queried slot (2, true); second action 1RD.
def cycle_b1_11_s21_15_table : PartialMachine := branch (some ⟨true, true, 2⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_11_s21_15 (m : Machine) (hm : compatible cycle_b1_11_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_11_s21_15_table 8 7 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_11_s21_15

-- B1=0RD; second queried slot (2, true); second action 0LB.
def cycle_b1_14_s21_04_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨false, false, 1⟩)
theorem cycle_b1_14_s21_04 (m : Machine) (hm : compatible cycle_b1_14_s21_04_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_04_table 11 1 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_04

-- B1=0RD; second queried slot (2, true); second action 1LB.
def cycle_b1_14_s21_05_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_14_s21_05 (m : Machine) (hm : compatible cycle_b1_14_s21_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_05_table 6 4 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_05

-- B1=0RD; second queried slot (2, true); second action 0RB.
def cycle_b1_14_s21_06_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨false, true, 1⟩)
theorem cycle_b1_14_s21_06 (m : Machine) (hm : compatible cycle_b1_14_s21_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_06_table 7 11 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_06

-- B1=0RD; second queried slot (2, true); second action 1RB.
def cycle_b1_14_s21_07_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_14_s21_07 (m : Machine) (hm : compatible cycle_b1_14_s21_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_07_table 1 13 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_07

-- B1=0RD; second queried slot (2, true); second action 0LC.
def cycle_b1_14_s21_08_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_14_s21_08 (m : Machine) (hm : compatible cycle_b1_14_s21_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_08_table 12 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_08

-- B1=0RD; second queried slot (2, true); second action 1LC.
def cycle_b1_14_s21_09_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, false, 2⟩)
theorem cycle_b1_14_s21_09 (m : Machine) (hm : compatible cycle_b1_14_s21_09_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_09_table 7 5 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_09

-- B1=0RD; second queried slot (2, true); second action 1RC.
def cycle_b1_14_s21_11_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, true, 2⟩)
theorem cycle_b1_14_s21_11 (m : Machine) (hm : compatible cycle_b1_14_s21_11_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_11_table 2 10 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_11

-- B1=0RD; second queried slot (2, true); second action 0LD.
def cycle_b1_14_s21_12_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_14_s21_12 (m : Machine) (hm : compatible cycle_b1_14_s21_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_12_table 7 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_12

-- B1=0RD; second queried slot (2, true); second action 1LD.
def cycle_b1_14_s21_13_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_14_s21_13 (m : Machine) (hm : compatible cycle_b1_14_s21_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_13_table 7 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_13

-- B1=0RD; second queried slot (2, true); second action 0RD.
def cycle_b1_14_s21_14_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨false, true, 3⟩)
theorem cycle_b1_14_s21_14 (m : Machine) (hm : compatible cycle_b1_14_s21_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_14_table 3 13 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_14

-- B1=0RD; second queried slot (2, true); second action 1RD.
def cycle_b1_14_s21_15_table : PartialMachine := branch (some ⟨false, true, 3⟩) (2, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_14_s21_15 (m : Machine) (hm : compatible cycle_b1_14_s21_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_14_s21_15_table 10 11 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_14_s21_15

-- B1=0LE; second queried slot (4, false); second action 0LC.
def cycle_b1_16_s40_08_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨false, false, 2⟩)
theorem cycle_b1_16_s40_08 (m : Machine) (hm : compatible cycle_b1_16_s40_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_08_table 9 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_08

-- B1=0LE; second queried slot (4, false); second action 0LD.
def cycle_b1_16_s40_12_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨false, false, 3⟩)
theorem cycle_b1_16_s40_12 (m : Machine) (hm : compatible cycle_b1_16_s40_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_12_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_12

-- B1=0LE; second queried slot (4, false); second action 1LD.
def cycle_b1_16_s40_13_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨true, false, 3⟩)
theorem cycle_b1_16_s40_13 (m : Machine) (hm : compatible cycle_b1_16_s40_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_13_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_13

-- B1=0LE; second queried slot (4, false); second action 0RD.
def cycle_b1_16_s40_14_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨false, true, 3⟩)
theorem cycle_b1_16_s40_14 (m : Machine) (hm : compatible cycle_b1_16_s40_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_14_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_14

-- B1=0LE; second queried slot (4, false); second action 0LE.
def cycle_b1_16_s40_16_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨false, false, 4⟩)
theorem cycle_b1_16_s40_16 (m : Machine) (hm : compatible cycle_b1_16_s40_16_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_16_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_16

-- B1=0LE; second queried slot (4, false); second action 1LE.
def cycle_b1_16_s40_17_table : PartialMachine := branch (some ⟨false, false, 4⟩) (4, false) (some ⟨true, false, 4⟩)
theorem cycle_b1_16_s40_17 (m : Machine) (hm : compatible cycle_b1_16_s40_17_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_16_s40_17_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_16_s40_17

-- B1=1LE; second queried slot (4, false); second action 0RB.
def cycle_b1_17_s40_06_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨false, true, 1⟩)
theorem cycle_b1_17_s40_06 (m : Machine) (hm : compatible cycle_b1_17_s40_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_06_table 6 2 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_06

-- B1=1LE; second queried slot (4, false); second action 0LC.
def cycle_b1_17_s40_08_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨false, false, 2⟩)
theorem cycle_b1_17_s40_08 (m : Machine) (hm : compatible cycle_b1_17_s40_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_08_table 9 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_08

-- B1=1LE; second queried slot (4, false); second action 0LD.
def cycle_b1_17_s40_12_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨false, false, 3⟩)
theorem cycle_b1_17_s40_12 (m : Machine) (hm : compatible cycle_b1_17_s40_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_12_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_12

-- B1=1LE; second queried slot (4, false); second action 1LD.
def cycle_b1_17_s40_13_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨true, false, 3⟩)
theorem cycle_b1_17_s40_13 (m : Machine) (hm : compatible cycle_b1_17_s40_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_13_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_13

-- B1=1LE; second queried slot (4, false); second action 1RD.
def cycle_b1_17_s40_15_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨true, true, 3⟩)
theorem cycle_b1_17_s40_15 (m : Machine) (hm : compatible cycle_b1_17_s40_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_15_table 5 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_15

-- B1=1LE; second queried slot (4, false); second action 0LE.
def cycle_b1_17_s40_16_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨false, false, 4⟩)
theorem cycle_b1_17_s40_16 (m : Machine) (hm : compatible cycle_b1_17_s40_16_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_16_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_16

-- B1=1LE; second queried slot (4, false); second action 1LE.
def cycle_b1_17_s40_17_table : PartialMachine := branch (some ⟨true, false, 4⟩) (4, false) (some ⟨true, false, 4⟩)
theorem cycle_b1_17_s40_17 (m : Machine) (hm : compatible cycle_b1_17_s40_17_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_17_s40_17_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_17_s40_17

-- B1=0RE; second queried slot (4, true); second action 1RB.
def cycle_b1_18_s41_07_table : PartialMachine := branch (some ⟨false, true, 4⟩) (4, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_18_s41_07 (m : Machine) (hm : compatible cycle_b1_18_s41_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_18_s41_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_18_s41_07

-- B1=0RE; second queried slot (4, true); second action 0LC.
def cycle_b1_18_s41_08_table : PartialMachine := branch (some ⟨false, true, 4⟩) (4, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_18_s41_08 (m : Machine) (hm : compatible cycle_b1_18_s41_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_18_s41_08_table 9 1 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_18_s41_08

-- B1=0RE; second queried slot (4, true); second action 0LD.
def cycle_b1_18_s41_12_table : PartialMachine := branch (some ⟨false, true, 4⟩) (4, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_18_s41_12 (m : Machine) (hm : compatible cycle_b1_18_s41_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_18_s41_12_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_18_s41_12

-- B1=0RE; second queried slot (4, true); second action 1LD.
def cycle_b1_18_s41_13_table : PartialMachine := branch (some ⟨false, true, 4⟩) (4, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_18_s41_13 (m : Machine) (hm : compatible cycle_b1_18_s41_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_18_s41_13_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_18_s41_13

-- B1=1RE; second queried slot (4, true); second action 1LB.
def cycle_b1_19_s41_05_table : PartialMachine := branch (some ⟨true, true, 4⟩) (4, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_19_s41_05 (m : Machine) (hm : compatible cycle_b1_19_s41_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_19_s41_05_table 6 2 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_19_s41_05

-- B1=1RE; second queried slot (4, true); second action 1RB.
def cycle_b1_19_s41_07_table : PartialMachine := branch (some ⟨true, true, 4⟩) (4, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_19_s41_07 (m : Machine) (hm : compatible cycle_b1_19_s41_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_19_s41_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_19_s41_07

-- B1=1RE; second queried slot (4, true); second action 1RD.
def cycle_b1_19_s41_15_table : PartialMachine := branch (some ⟨true, true, 4⟩) (4, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_19_s41_15 (m : Machine) (hm : compatible cycle_b1_19_s41_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_19_s41_15_table 8 7 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_19_s41_15

-- B1=0LF; second queried slot (5, false); second action 0LC.
def cycle_b1_20_s50_08_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨false, false, 2⟩)
theorem cycle_b1_20_s50_08 (m : Machine) (hm : compatible cycle_b1_20_s50_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_08_table 9 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_08

-- B1=0LF; second queried slot (5, false); second action 0LD.
def cycle_b1_20_s50_12_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨false, false, 3⟩)
theorem cycle_b1_20_s50_12 (m : Machine) (hm : compatible cycle_b1_20_s50_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_12_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_12

-- B1=0LF; second queried slot (5, false); second action 1LD.
def cycle_b1_20_s50_13_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨true, false, 3⟩)
theorem cycle_b1_20_s50_13 (m : Machine) (hm : compatible cycle_b1_20_s50_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_13_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_13

-- B1=0LF; second queried slot (5, false); second action 0RD.
def cycle_b1_20_s50_14_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨false, true, 3⟩)
theorem cycle_b1_20_s50_14 (m : Machine) (hm : compatible cycle_b1_20_s50_14_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_14_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_14

-- B1=0LF; second queried slot (5, false); second action 0LF.
def cycle_b1_20_s50_20_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨false, false, 5⟩)
theorem cycle_b1_20_s50_20 (m : Machine) (hm : compatible cycle_b1_20_s50_20_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_20_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_20

-- B1=0LF; second queried slot (5, false); second action 1LF.
def cycle_b1_20_s50_21_table : PartialMachine := branch (some ⟨false, false, 5⟩) (5, false) (some ⟨true, false, 5⟩)
theorem cycle_b1_20_s50_21 (m : Machine) (hm : compatible cycle_b1_20_s50_21_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_20_s50_21_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_20_s50_21

-- B1=1LF; second queried slot (5, false); second action 0RB.
def cycle_b1_21_s50_06_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨false, true, 1⟩)
theorem cycle_b1_21_s50_06 (m : Machine) (hm : compatible cycle_b1_21_s50_06_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_06_table 6 2 true (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_06

-- B1=1LF; second queried slot (5, false); second action 0LC.
def cycle_b1_21_s50_08_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨false, false, 2⟩)
theorem cycle_b1_21_s50_08 (m : Machine) (hm : compatible cycle_b1_21_s50_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_08_table 9 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_08

-- B1=1LF; second queried slot (5, false); second action 0LD.
def cycle_b1_21_s50_12_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨false, false, 3⟩)
theorem cycle_b1_21_s50_12 (m : Machine) (hm : compatible cycle_b1_21_s50_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_12_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_12

-- B1=1LF; second queried slot (5, false); second action 1LD.
def cycle_b1_21_s50_13_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨true, false, 3⟩)
theorem cycle_b1_21_s50_13 (m : Machine) (hm : compatible cycle_b1_21_s50_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_13_table 8 1 false (-2) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_13

-- B1=1LF; second queried slot (5, false); second action 1RD.
def cycle_b1_21_s50_15_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨true, true, 3⟩)
theorem cycle_b1_21_s50_15 (m : Machine) (hm : compatible cycle_b1_21_s50_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_15_table 5 3 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_15

-- B1=1LF; second queried slot (5, false); second action 0LF.
def cycle_b1_21_s50_20_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨false, false, 5⟩)
theorem cycle_b1_21_s50_20 (m : Machine) (hm : compatible cycle_b1_21_s50_20_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_20_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_20

-- B1=1LF; second queried slot (5, false); second action 1LF.
def cycle_b1_21_s50_21_table : PartialMachine := branch (some ⟨true, false, 5⟩) (5, false) (some ⟨true, false, 5⟩)
theorem cycle_b1_21_s50_21 (m : Machine) (hm : compatible cycle_b1_21_s50_21_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_21_s50_21_table 7 1 false (-1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_21_s50_21

-- B1=0RF; second queried slot (5, true); second action 1RB.
def cycle_b1_22_s51_07_table : PartialMachine := branch (some ⟨false, true, 5⟩) (5, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_22_s51_07 (m : Machine) (hm : compatible cycle_b1_22_s51_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_22_s51_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_22_s51_07

-- B1=0RF; second queried slot (5, true); second action 0LC.
def cycle_b1_22_s51_08_table : PartialMachine := branch (some ⟨false, true, 5⟩) (5, true) (some ⟨false, false, 2⟩)
theorem cycle_b1_22_s51_08 (m : Machine) (hm : compatible cycle_b1_22_s51_08_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_22_s51_08_table 9 1 false (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_22_s51_08

-- B1=0RF; second queried slot (5, true); second action 0LD.
def cycle_b1_22_s51_12_table : PartialMachine := branch (some ⟨false, true, 5⟩) (5, true) (some ⟨false, false, 3⟩)
theorem cycle_b1_22_s51_12 (m : Machine) (hm : compatible cycle_b1_22_s51_12_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_22_s51_12_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_22_s51_12

-- B1=0RF; second queried slot (5, true); second action 1LD.
def cycle_b1_22_s51_13_table : PartialMachine := branch (some ⟨false, true, 5⟩) (5, true) (some ⟨true, false, 3⟩)
theorem cycle_b1_22_s51_13 (m : Machine) (hm : compatible cycle_b1_22_s51_13_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_22_s51_13_table 8 1 false (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_22_s51_13

-- B1=1RF; second queried slot (5, true); second action 1LB.
def cycle_b1_23_s51_05_table : PartialMachine := branch (some ⟨true, true, 5⟩) (5, true) (some ⟨true, false, 1⟩)
theorem cycle_b1_23_s51_05 (m : Machine) (hm : compatible cycle_b1_23_s51_05_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_23_s51_05_table 6 2 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_23_s51_05

-- B1=1RF; second queried slot (5, true); second action 1RB.
def cycle_b1_23_s51_07_table : PartialMachine := branch (some ⟨true, true, 5⟩) (5, true) (some ⟨true, true, 1⟩)
theorem cycle_b1_23_s51_07 (m : Machine) (hm : compatible cycle_b1_23_s51_07_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_23_s51_07_table 1 9 true (0) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_23_s51_07

-- B1=1RF; second queried slot (5, true); second action 1RD.
def cycle_b1_23_s51_15_table : PartialMachine := branch (some ⟨true, true, 5⟩) (5, true) (some ⟨true, true, 3⟩)
theorem cycle_b1_23_s51_15 (m : Machine) (hm : compatible cycle_b1_23_s51_15_table m) : NeverHalts m :=
  zipCycle_sound cycle_b1_23_s51_15_table 8 7 true (1) (by decide) (by decide +kernel) m hm
#print axioms cycle_b1_23_s51_15

-- 132 distinct five-hole cylinders; B1=0RC omitted because its C1 cycles are already in the Raw44 B1=0RC proof programme.
end BB6.Agent16Raw44Depth2

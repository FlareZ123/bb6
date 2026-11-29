import Raw49C80

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80Counter

/-- Little-endian binary digits, with the least significant bit first. -/
def bitsLSB : Nat → List Bool
  | 0 => []
  | n+1 => decide ((n+1) % 2 = 1) :: bitsLSB ((n+1) / 2)
termination_by n => n
decreasing_by omega

/-- Each binary digit is represented on tape by a triple of equal symbols. -/
def encodeBits (n : Nat) : List Bool :=
  (bitsLSB n).flatMap (fun b => [b,b,b])

/-- Five leading zeros delimit the triple-coded binary counter. -/
def counter (n : Nat) : List Bool :=
  List.replicate 5 false ++ encodeBits n

/-- The number of consecutive low-order one bits, i.e. the binary carry
    length when incrementing n. -/
def trailingOnes : Nat → Nat
  | 0 => 0
  | n+1 =>
      if (n+1) % 2 = 1 then 1 + trailingOnes ((n+1) / 2) else 0
termination_by n => n
decreasing_by omega

/-- Empirically observed long-phase duration for the C80 binary-counter
    trajectory. The universal transition theorem remains open. -/
def longCost (n : Nat) : Nat :=
  18*n + 84 + 8*trailingOnes n

theorem counter1_eq : counter 1 = BB6.Agent19Raw49C80.counter1 := by decide
theorem counter2_eq : counter 2 = BB6.Agent19Raw49C80.counter2 := by decide
theorem counter3_eq : counter 3 = BB6.Agent19Raw49C80.counter3 := by decide
theorem counter4_eq : counter 4 = BB6.Agent19Raw49C80.counter4 := by decide
theorem counter5_eq : counter 5 = BB6.Agent19Raw49C80.counter5 := by decide
theorem counter6_eq : counter 6 = BB6.Agent19Raw49C80.counter6 := by decide
theorem counter7_eq : counter 7 = BB6.Agent19Raw49C80.counter7 := by decide

theorem longCost1 : longCost 1 = 110 := by decide
theorem longCost2 : longCost 2 = 120 := by decide
theorem longCost3 : longCost 3 = 154 := by decide
theorem longCost4 : longCost 4 = 156 := by decide
theorem longCost5 : longCost 5 = 182 := by decide
theorem longCost6 : longCost 6 = 192 := by decide

#print axioms bitsLSB
#print axioms trailingOnes
#print axioms counter1_eq
#print axioms counter7_eq
#print axioms longCost1
#print axioms longCost6
end BB6.Agent19Raw49C80Counter

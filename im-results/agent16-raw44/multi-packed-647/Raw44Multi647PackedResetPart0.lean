import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ1 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111") (b "00111") 0 (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp0 : MAction := .steps 1
theorem resetH0 : resetOp0.exec table resetZ0 = some resetZ1 := by decide +kernel
theorem resetR0 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ0.eval e) = some (resetZ1.eval e) := by
  simpa only [resetOp0,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp0 resetH0 e
def resetZ2 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp1 : MAction := .right (b "1") (b "111110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH1 : resetOp1.exec table resetZ1 = some resetZ2 := by decide +kernel
theorem resetR1 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ1.eval e) = some (resetZ2.eval e) := by
  simpa only [resetOp1,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp1 resetH1 e
def resetZ3 : MZ := ⟨2,(.periodic (b "011101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp2 : MAction := .steps 64
theorem resetH2 : resetOp2.exec table resetZ2 = some resetZ3 := by decide +kernel
theorem resetR2 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ2.eval e) = some (resetZ3.eval e) := by
  simpa only [resetOp2,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp2 resetH2 e
def resetZ4 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp3 : MAction := .steps 22
theorem resetH3 : resetOp3.exec table resetZ3 = some resetZ4 := by decide +kernel
theorem resetR3 (e : Nat → Nat) : run0 table (clock 0 0 0 0 22 e) (resetZ3.eval e) = some (resetZ4.eval e) := by
  simpa only [resetOp3,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp3 resetH3 e
def resetZ5 : MZ := ⟨1,(.lit (b "1111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp4 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH4 : resetOp4.exec table resetZ4 = some resetZ5 := by decide +kernel
theorem resetR4 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ4.eval e) = some (resetZ5.eval e) := by
  simpa only [resetOp4,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp4 resetH4 e
def resetZ6 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp5 : MAction := .steps 44
theorem resetH5 : resetOp5.exec table resetZ5 = some resetZ6 := by decide +kernel
theorem resetR5 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (resetZ5.eval e) = some (resetZ6.eval e) := by
  simpa only [resetOp5,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp5 resetH5 e
def resetZ7 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111100111001110011100011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp6 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH6 : resetOp6.exec table resetZ6 = some resetZ7 := by decide +kernel
theorem resetR6 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ6.eval e) = some (resetZ7.eval e) := by
  simpa only [resetOp6,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp6 resetH6 e
def resetZ8 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp7 : MAction := .steps 64
theorem resetH7 : resetOp7.exec table resetZ7 = some resetZ8 := by decide +kernel
theorem resetR7 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ7.eval e) = some (resetZ8.eval e) := by
  simpa only [resetOp7,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp7 resetH7 e
def resetZ9 : MZ := ⟨1,(.periodic (b "1110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp8 : MAction := .steps 18
theorem resetH8 : resetOp8.exec table resetZ8 = some resetZ9 := by decide +kernel
theorem resetR8 (e : Nat → Nat) : run0 table (clock 0 0 0 0 18 e) (resetZ8.eval e) = some (resetZ9.eval e) := by
  simpa only [resetOp8,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp8 resetH8 e
def resetZ10 : MZ := ⟨1,(.lit (b "11101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp9 : MAction := .left (b "1110111101111011110111101") (b "") (b "11101") (b "01110") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH9 : resetOp9.exec table resetZ9 = some resetZ10 := by decide +kernel
theorem resetR9 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ9.eval e) = some (resetZ10.eval e) := by
  simpa only [resetOp9,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp9 resetH9 e
def resetZ11 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "11111001110011100111001110") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp10 : MAction := .steps 52
theorem resetH10 : resetOp10.exec table resetZ10 = some resetZ11 := by decide +kernel
theorem resetR10 (e : Nat → Nat) : run0 table (clock 0 0 0 0 52 e) (resetZ10.eval e) = some (resetZ11.eval e) := by
  simpa only [resetOp10,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp10 resetH10 e
def resetZ12 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111110011100111001110011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp11 : MAction := .right (b "1") (b "11111001110011100111001110") (b "01110") (b "11101") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH11 : resetOp11.exec table resetZ11 = some resetZ12 := by decide +kernel
theorem resetR11 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ11.eval e) = some (resetZ12.eval e) := by
  simpa only [resetOp11,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp11 resetH11 e
def resetZ13 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp12 : MAction := .steps 64
theorem resetH12 : resetOp12.exec table resetZ12 = some resetZ13 := by decide +kernel
theorem resetR12 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ12.eval e) = some (resetZ13.eval e) := by
  simpa only [resetOp12,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp12 resetH12 e
def resetZ14 : MZ := ⟨1,(.periodic (b "111010111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0000111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp13 : MAction := .steps 64
theorem resetH13 : resetOp13.exec table resetZ13 = some resetZ14 := by decide +kernel
theorem resetR13 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ13.eval e) = some (resetZ14.eval e) := by
  simpa only [resetOp13,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp13 resetH13 e
def resetZ15 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp14 : MAction := .steps 34
theorem resetH14 : resetOp14.exec table resetZ14 = some resetZ15 := by decide +kernel
theorem resetR14 (e : Nat → Nat) : run0 table (clock 0 0 0 0 34 e) (resetZ14.eval e) = some (resetZ15.eval e) := by
  simpa only [resetOp14,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp14 resetH14 e

def resetOp15 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH15 : resetOp15.exec table resetZ15 = some resetZ16 := by decide +kernel
theorem resetR15 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ15.eval e) = some (resetZ16.eval e) := by
  simpa only [resetOp15,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp15 resetH15 e

theorem resetPart0 (e : Nat → Nat) : run0 table (clock 84 0 0 0 427 e) (resetZ0.eval e) = some (resetZ16.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR0 e) (resetR1 e)) (clockJoin (resetR2 e) (resetR3 e))) (clockJoin (clockJoin (resetR4 e) (resetR5 e)) (clockJoin (resetR6 e) (resetR7 e)))) (clockJoin (clockJoin (clockJoin (resetR8 e) (resetR9 e)) (clockJoin (resetR10 e) (resetR11 e))) (clockJoin (clockJoin (resetR12 e) (resetR13 e)) (clockJoin (resetR14 e) (resetR15 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

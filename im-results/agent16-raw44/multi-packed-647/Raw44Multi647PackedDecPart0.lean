import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ1 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111") (b "00111") 0 (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp0 : MAction := .steps 1
theorem decH0 : decOp0.exec table decZ0 = some decZ1 := by decide +kernel
theorem decR0 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ0.eval e) = some (decZ1.eval e) := by
  simpa only [decOp0,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp0 decH0 e
def decZ2 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp1 : MAction := .right (b "1") (b "111110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH1 : decOp1.exec table decZ1 = some decZ2 := by decide +kernel
theorem decR1 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ1.eval e) = some (decZ2.eval e) := by
  simpa only [decOp1,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp1 decH1 e
def decZ3 : MZ := ⟨2,(.periodic (b "011101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp2 : MAction := .steps 64
theorem decH2 : decOp2.exec table decZ2 = some decZ3 := by decide +kernel
theorem decR2 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ2.eval e) = some (decZ3.eval e) := by
  simpa only [decOp2,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp2 decH2 e
def decZ4 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp3 : MAction := .steps 22
theorem decH3 : decOp3.exec table decZ3 = some decZ4 := by decide +kernel
theorem decR3 (e : Nat → Nat) : run0 table (clock 0 0 0 0 22 e) (decZ3.eval e) = some (decZ4.eval e) := by
  simpa only [decOp3,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp3 decH3 e
def decZ5 : MZ := ⟨1,(.lit (b "1111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp4 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH4 : decOp4.exec table decZ4 = some decZ5 := by decide +kernel
theorem decR4 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ4.eval e) = some (decZ5.eval e) := by
  simpa only [decOp4,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp4 decH4 e
def decZ6 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp5 : MAction := .steps 44
theorem decH5 : decOp5.exec table decZ5 = some decZ6 := by decide +kernel
theorem decR5 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (decZ5.eval e) = some (decZ6.eval e) := by
  simpa only [decOp5,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp5 decH5 e
def decZ7 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111100111001110011100011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp6 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH6 : decOp6.exec table decZ6 = some decZ7 := by decide +kernel
theorem decR6 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ6.eval e) = some (decZ7.eval e) := by
  simpa only [decOp6,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp6 decH6 e
def decZ8 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp7 : MAction := .steps 64
theorem decH7 : decOp7.exec table decZ7 = some decZ8 := by decide +kernel
theorem decR7 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ7.eval e) = some (decZ8.eval e) := by
  simpa only [decOp7,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp7 decH7 e
def decZ9 : MZ := ⟨1,(.periodic (b "1110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp8 : MAction := .steps 18
theorem decH8 : decOp8.exec table decZ8 = some decZ9 := by decide +kernel
theorem decR8 (e : Nat → Nat) : run0 table (clock 0 0 0 0 18 e) (decZ8.eval e) = some (decZ9.eval e) := by
  simpa only [decOp8,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp8 decH8 e
def decZ10 : MZ := ⟨1,(.lit (b "11101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp9 : MAction := .left (b "1110111101111011110111101") (b "") (b "11101") (b "01110") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH9 : decOp9.exec table decZ9 = some decZ10 := by decide +kernel
theorem decR9 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ9.eval e) = some (decZ10.eval e) := by
  simpa only [decOp9,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp9 decH9 e
def decZ11 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "11111001110011100111001110") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp10 : MAction := .steps 52
theorem decH10 : decOp10.exec table decZ10 = some decZ11 := by decide +kernel
theorem decR10 (e : Nat → Nat) : run0 table (clock 0 0 0 0 52 e) (decZ10.eval e) = some (decZ11.eval e) := by
  simpa only [decOp10,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp10 decH10 e
def decZ12 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111110011100111001110011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp11 : MAction := .right (b "1") (b "11111001110011100111001110") (b "01110") (b "11101") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH11 : decOp11.exec table decZ11 = some decZ12 := by decide +kernel
theorem decR11 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ11.eval e) = some (decZ12.eval e) := by
  simpa only [decOp11,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp11 decH11 e
def decZ13 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp12 : MAction := .steps 64
theorem decH12 : decOp12.exec table decZ12 = some decZ13 := by decide +kernel
theorem decR12 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ12.eval e) = some (decZ13.eval e) := by
  simpa only [decOp12,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp12 decH12 e
def decZ14 : MZ := ⟨1,(.periodic (b "111010111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0000111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp13 : MAction := .steps 64
theorem decH13 : decOp13.exec table decZ13 = some decZ14 := by decide +kernel
theorem decR13 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ13.eval e) = some (decZ14.eval e) := by
  simpa only [decOp13,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp13 decH13 e
def decZ15 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp14 : MAction := .steps 34
theorem decH14 : decOp14.exec table decZ14 = some decZ15 := by decide +kernel
theorem decR14 (e : Nat → Nat) : run0 table (clock 0 0 0 0 34 e) (decZ14.eval e) = some (decZ15.eval e) := by
  simpa only [decOp14,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp14 decH14 e

def decOp15 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH15 : decOp15.exec table decZ15 = some decZ16 := by decide +kernel
theorem decR15 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ15.eval e) = some (decZ16.eval e) := by
  simpa only [decOp15,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp15 decH15 e

theorem decPart0 (e : Nat → Nat) : run0 table (clock 84 0 0 0 427 e) (decZ0.eval e) = some (decZ16.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR0 e) (decR1 e)) (clockJoin (decR2 e) (decR3 e))) (clockJoin (clockJoin (decR4 e) (decR5 e)) (clockJoin (decR6 e) (decR7 e)))) (clockJoin (clockJoin (clockJoin (decR8 e) (decR9 e)) (clockJoin (decR10 e) (decR11 e))) (clockJoin (clockJoin (decR12 e) (decR13 e)) (clockJoin (decR14 e) (decR15 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

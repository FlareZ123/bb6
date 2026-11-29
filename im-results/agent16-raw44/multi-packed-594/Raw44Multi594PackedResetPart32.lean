import Raw44Multi594PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ33 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp32 : MAction := .steps 61
theorem resetH32 : resetOp32.exec table resetZ32 = some resetZ33 := by decide +kernel
theorem resetR32 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ32.eval e) = some (resetZ33.eval e) := by
  simpa only [resetOp32,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp32 resetH32 e
def resetZ34 : MZ := ⟨4,(.periodic (b "1") (b "11110") 0 (.lit (b "11"))),(.periodic (b "111100111001110011100111001111111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp33 : MAction := .right (b "1") (b "11110011100111001110011100111") (b "00111") (b "11110") (.lit (b "11")) (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH33 : resetOp33.exec table resetZ33 = some resetZ34 := by decide +kernel
theorem resetR33 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ33.eval e) = some (resetZ34.eval e) := by
  simpa only [resetOp33,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp33 resetH33 e
def resetZ35 : MZ := ⟨2,(.periodic (b "0110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "111111001111111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp34 : MAction := .steps 64
theorem resetH34 : resetOp34.exec table resetZ34 = some resetZ35 := by decide +kernel
theorem resetR34 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ34.eval e) = some (resetZ35.eval e) := by
  simpa only [resetOp34,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp34 resetH34 e
def resetZ36 : MZ := ⟨1,(.periodic (b "111011110111101010101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "1100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp35 : MAction := .steps 64
theorem resetH35 : resetOp35.exec table resetZ35 = some resetZ36 := by decide +kernel
theorem resetR35 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ35.eval e) = some (resetZ36.eval e) := by
  simpa only [resetOp35,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp35 resetH35 e
def resetZ37 : MZ := ⟨1,(.periodic (b "11011110101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "00111001110100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp36 : MAction := .steps 64
theorem resetH36 : resetOp36.exec table resetZ36 = some resetZ37 := by decide +kernel
theorem resetR36 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ36.eval e) = some (resetZ37.eval e) := by
  simpa only [resetOp36,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp36 resetH36 e
def resetZ38 : MZ := ⟨3,(.periodic (b "01111101111111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "10011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp37 : MAction := .steps 64
theorem resetH37 : resetOp37.exec table resetZ37 = some resetZ38 := by decide +kernel
theorem resetR37 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ37.eval e) = some (resetZ38.eval e) := by
  simpa only [resetOp37,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp37 resetH37 e
def resetZ39 : MZ := ⟨1,(.periodic (b "1111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp38 : MAction := .steps 14
theorem resetH38 : resetOp38.exec table resetZ38 = some resetZ39 := by decide +kernel
theorem resetR38 (e : Nat → Nat) : run0 table (clock 0 0 0 0 14 e) (resetZ38.eval e) = some (resetZ39.eval e) := by
  simpa only [resetOp38,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp38 resetH38 e
def resetZ40 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp39 : MAction := .left (b "1111011110111101111011110") (b "") (b "11110") (b "11100") (.lit (b "11")) (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH39 : resetOp39.exec table resetZ39 = some resetZ40 := by decide +kernel
theorem resetR39 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ39.eval e) = some (resetZ40.eval e) := by
  simpa only [resetOp39,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp39 resetH39 e
def resetZ41 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111001110011100") (b "11100") 0 (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp40 : MAction := .steps 53
theorem resetH40 : resetOp40.exec table resetZ40 = some resetZ41 := by decide +kernel
theorem resetR40 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (resetZ40.eval e) = some (resetZ41.eval e) := by
  simpa only [resetOp40,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp40 resetH40 e
def resetZ42 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111110011100111001110011100000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp41 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH41 : resetOp41.exec table resetZ41 = some resetZ42 := by decide +kernel
theorem resetR41 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ41.eval e) = some (resetZ42.eval e) := by
  simpa only [resetOp41,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp41 resetH41 e
def resetZ43 : MZ := ⟨1,(.periodic (b "0101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp42 : MAction := .steps 64
theorem resetH42 : resetOp42.exec table resetZ42 = some resetZ43 := by decide +kernel
theorem resetR42 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ42.eval e) = some (resetZ43.eval e) := by
  simpa only [resetOp42,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp42 resetH42 e
def resetZ44 : MZ := ⟨1,(.periodic (b "0111101111011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp43 : MAction := .steps 64
theorem resetH43 : resetOp43.exec table resetZ43 = some resetZ44 := by decide +kernel
theorem resetR43 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ43.eval e) = some (resetZ44.eval e) := by
  simpa only [resetOp43,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp43 resetH43 e
def resetZ45 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp44 : MAction := .steps 26
theorem resetH44 : resetOp44.exec table resetZ44 = some resetZ45 := by decide +kernel
theorem resetR44 (e : Nat → Nat) : run0 table (clock 0 0 0 0 26 e) (resetZ44.eval e) = some (resetZ45.eval e) := by
  simpa only [resetOp44,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp44 resetH44 e
def resetZ46 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp45 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH45 : resetOp45.exec table resetZ45 = some resetZ46 := by decide +kernel
theorem resetR45 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ45.eval e) = some (resetZ46.eval e) := by
  simpa only [resetOp45,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp45 resetH45 e
def resetZ47 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp46 : MAction := .steps 61
theorem resetH46 : resetOp46.exec table resetZ46 = some resetZ47 := by decide +kernel
theorem resetR46 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ46.eval e) = some (resetZ47.eval e) := by
  simpa only [resetOp46,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp46 resetH46 e

def resetOp47 : MAction := .right (b "1") (b "11110011100111001110011100111") (b "00111") (b "11110") (.lit (b "11")) (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH47 : resetOp47.exec table resetZ47 = some resetZ48 := by decide +kernel
theorem resetR47 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ47.eval e) = some (resetZ48.eval e) := by
  simpa only [resetOp47,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp47 resetH47 e

theorem resetPart32 (e : Nat → Nat) : run0 table (clock 69 0 0 0 599 e) (resetZ32.eval e) = some (resetZ48.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR32 e) (resetR33 e)) (clockJoin (resetR34 e) (resetR35 e))) (clockJoin (clockJoin (resetR36 e) (resetR37 e)) (clockJoin (resetR38 e) (resetR39 e)))) (clockJoin (clockJoin (clockJoin (resetR40 e) (resetR41 e)) (clockJoin (resetR42 e) (resetR43 e))) (clockJoin (clockJoin (resetR44 e) (resetR45 e)) (clockJoin (resetR46 e) (resetR47 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

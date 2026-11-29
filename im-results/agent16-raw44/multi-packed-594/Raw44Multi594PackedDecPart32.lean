import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ33 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111100111001110011100111000000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp32 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "0000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH32 : decOp32.exec table decZ32 = some decZ33 := by decide +kernel
theorem decR32 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ32.eval e) = some (decZ33.eval e) := by
  simpa only [decOp32,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp32 decH32 e
def decZ34 : MZ := ⟨1,(.periodic (b "0101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111000000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp33 : MAction := .steps 64
theorem decH33 : decOp33.exec table decZ33 = some decZ34 := by decide +kernel
theorem decR33 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ33.eval e) = some (decZ34.eval e) := by
  simpa only [decOp33,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp33 decH33 e
def decZ35 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp34 : MAction := .steps 30
theorem decH34 : decOp34.exec table decZ34 = some decZ35 := by decide +kernel
theorem decR34 (e : Nat → Nat) : run0 table (clock 0 0 0 0 30 e) (decZ34.eval e) = some (decZ35.eval e) := by
  simpa only [decOp34,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp34 decH34 e
def decZ36 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp35 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH35 : decOp35.exec table decZ35 = some decZ36 := by decide +kernel
theorem decR35 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ35.eval e) = some (decZ36.eval e) := by
  simpa only [decOp35,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp35 decH35 e
def decZ37 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp36 : MAction := .steps 61
theorem decH36 : decOp36.exec table decZ36 = some decZ37 := by decide +kernel
theorem decR36 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ36.eval e) = some (decZ37.eval e) := by
  simpa only [decOp36,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp36 decH36 e
def decZ38 : MZ := ⟨4,(.periodic (b "1") (b "11110") 0 (.lit (b "11"))),(.periodic (b "11110011100111001110011100111111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp37 : MAction := .right (b "1") (b "11110011100111001110011100111") (b "00111") (b "11110") (.lit (b "11")) (.periodic (b "111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH37 : decOp37.exec table decZ37 = some decZ38 := by decide +kernel
theorem decR37 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ37.eval e) = some (decZ38.eval e) := by
  simpa only [decOp37,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp37 decH37 e
def decZ39 : MZ := ⟨2,(.periodic (b "0110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "11111100111111111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp38 : MAction := .steps 64
theorem decH38 : decOp38.exec table decZ38 = some decZ39 := by decide +kernel
theorem decR38 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ38.eval e) = some (decZ39.eval e) := by
  simpa only [decOp38,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp38 decH38 e
def decZ40 : MZ := ⟨1,(.periodic (b "111011110111101010101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp39 : MAction := .steps 64
theorem decH39 : decOp39.exec table decZ39 = some decZ40 := by decide +kernel
theorem decR39 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ39.eval e) = some (decZ40.eval e) := by
  simpa only [decOp39,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp39 decH39 e
def decZ41 : MZ := ⟨1,(.periodic (b "11011110101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "0011100111010001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp40 : MAction := .steps 64
theorem decH40 : decOp40.exec table decZ40 = some decZ41 := by decide +kernel
theorem decR40 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ40.eval e) = some (decZ41.eval e) := by
  simpa only [decOp40,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp40 decH40 e
def decZ42 : MZ := ⟨3,(.periodic (b "01111101111111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "1001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp41 : MAction := .steps 64
theorem decH41 : decOp41.exec table decZ41 = some decZ42 := by decide +kernel
theorem decR41 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ41.eval e) = some (decZ42.eval e) := by
  simpa only [decOp41,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp41 decH41 e
def decZ43 : MZ := ⟨1,(.periodic (b "1111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "00011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp42 : MAction := .steps 14
theorem decH42 : decOp42.exec table decZ42 = some decZ43 := by decide +kernel
theorem decR42 (e : Nat → Nat) : run0 table (clock 0 0 0 0 14 e) (decZ42.eval e) = some (decZ43.eval e) := by
  simpa only [decOp42,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp42 decH42 e
def decZ44 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "00011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp43 : MAction := .left (b "1111011110111101111011110") (b "") (b "11110") (b "11100") (.lit (b "11")) (.periodic (b "00011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH43 : decOp43.exec table decZ43 = some decZ44 := by decide +kernel
theorem decR43 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ43.eval e) = some (decZ44.eval e) := by
  simpa only [decOp43,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp43 decH43 e
def decZ45 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111001110011100") (b "11100") 0 (.periodic (b "00011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp44 : MAction := .steps 53
theorem decH44 : decOp44.exec table decZ44 = some decZ45 := by decide +kernel
theorem decR44 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (decZ44.eval e) = some (decZ45.eval e) := by
  simpa only [decOp44,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp44 decH44 e
def decZ46 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111001110000011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp45 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "00011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH45 : decOp45.exec table decZ45 = some decZ46 := by decide +kernel
theorem decR45 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ45.eval e) = some (decZ46.eval e) := by
  simpa only [decOp45,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp45 decH45 e
def decZ47 : MZ := ⟨1,(.periodic (b "0101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110000011100111001110011100001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp46 : MAction := .steps 64
theorem decH46 : decOp46.exec table decZ46 = some decZ47 := by decide +kernel
theorem decR46 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ46.eval e) = some (decZ47.eval e) := by
  simpa only [decOp46,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp46 decH46 e

def decOp47 : MAction := .steps 64
theorem decH47 : decOp47.exec table decZ47 = some decZ48 := by decide +kernel
theorem decR47 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ47.eval e) = some (decZ48.eval e) := by
  simpa only [decOp47,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp47 decH47 e

theorem decPart32 (e : Nat → Nat) : run0 table (clock 69 0 0 0 606 e) (decZ32.eval e) = some (decZ48.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR32 e) (decR33 e)) (clockJoin (decR34 e) (decR35 e))) (clockJoin (clockJoin (decR36 e) (decR37 e)) (clockJoin (decR38 e) (decR39 e)))) (clockJoin (clockJoin (clockJoin (decR40 e) (decR41 e)) (clockJoin (decR42 e) (decR43 e))) (clockJoin (clockJoin (decR44 e) (decR45 e)) (clockJoin (decR46 e) (decR47 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

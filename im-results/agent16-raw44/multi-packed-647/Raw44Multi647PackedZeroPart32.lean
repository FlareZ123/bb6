import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ33 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp32 : MAction := .steps 61
theorem zeroH32 : zeroOp32.exec table zeroZ32 = some zeroZ33 := by decide +kernel
theorem zeroR32 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ32.eval e) = some (zeroZ33.eval e) := by
  simpa only [zeroOp32,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp32 zeroH32 e
def zeroZ34 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001111111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp33 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH33 : zeroOp33.exec table zeroZ33 = some zeroZ34 := by decide +kernel
theorem zeroR33 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ33.eval e) = some (zeroZ34.eval e) := by
  simpa only [zeroOp33,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp33 zeroH33 e
def zeroZ35 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001111111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp34 : MAction := .steps 64
theorem zeroH34 : zeroOp34.exec table zeroZ34 = some zeroZ35 := by decide +kernel
theorem zeroR34 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ34.eval e) = some (zeroZ35.eval e) := by
  simpa only [zeroOp34,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp34 zeroH34 e
def zeroZ36 : MZ := ⟨1,(.periodic (b "010101111010101011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp35 : MAction := .steps 64
theorem zeroH35 : zeroOp35.exec table zeroZ35 = some zeroZ36 := by decide +kernel
theorem zeroR35 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ35.eval e) = some (zeroZ36.eval e) := by
  simpa only [zeroOp35,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp35 zeroH35 e
def zeroZ37 : MZ := ⟨0,(.periodic (b "11111011110111101011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "101100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp36 : MAction := .steps 64
theorem zeroH36 : zeroOp36.exec table zeroZ36 = some zeroZ37 := by decide +kernel
theorem zeroR36 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ36.eval e) = some (zeroZ37.eval e) := by
  simpa only [zeroOp36,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp36 zeroH36 e
def zeroZ38 : MZ := ⟨2,(.periodic (b "11110111101111011111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp37 : MAction := .steps 64
theorem zeroH37 : zeroOp37.exec table zeroZ37 = some zeroZ38 := by decide +kernel
theorem zeroR37 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ37.eval e) = some (zeroZ38.eval e) := by
  simpa only [zeroOp37,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp37 zeroH37 e
def zeroZ39 : MZ := ⟨1,(.periodic (b "11110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp38 : MAction := .steps 44
theorem zeroH38 : zeroOp38.exec table zeroZ38 = some zeroZ39 := by decide +kernel
theorem zeroR38 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (zeroZ38.eval e) = some (zeroZ39.eval e) := by
  simpa only [zeroOp38,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp38 zeroH38 e
def zeroZ40 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp39 : MAction := .left (b "11110111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH39 : zeroOp39.exec table zeroZ39 = some zeroZ40 := by decide +kernel
theorem zeroR39 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ39.eval e) = some (zeroZ40.eval e) := by
  simpa only [zeroOp39,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp39 zeroH39 e
def zeroZ41 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111001110011100") (b "11100") 0 (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp40 : MAction := .steps 53
theorem zeroH40 : zeroOp40.exec table zeroZ40 = some zeroZ41 := by decide +kernel
theorem zeroR40 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (zeroZ40.eval e) = some (zeroZ41.eval e) := by
  simpa only [zeroOp40,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp40 zeroH40 e
def zeroZ42 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111110011100111001110011100000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp41 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH41 : zeroOp41.exec table zeroZ41 = some zeroZ42 := by decide +kernel
theorem zeroR41 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ41.eval e) = some (zeroZ42.eval e) := by
  simpa only [zeroOp41,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp41 zeroH41 e
def zeroZ43 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100000111001110011100111000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp42 : MAction := .steps 64
theorem zeroH42 : zeroOp42.exec table zeroZ42 = some zeroZ43 := by decide +kernel
theorem zeroR42 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ42.eval e) = some (zeroZ43.eval e) := by
  simpa only [zeroOp42,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp42 zeroH42 e
def zeroZ44 : MZ := ⟨5,(.periodic (b "11110111101111011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11000011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp43 : MAction := .steps 64
theorem zeroH43 : zeroOp43.exec table zeroZ43 = some zeroZ44 := by decide +kernel
theorem zeroR43 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ43.eval e) = some (zeroZ44.eval e) := by
  simpa only [zeroOp43,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp43 zeroH43 e
def zeroZ45 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp44 : MAction := .steps 46
theorem zeroH44 : zeroOp44.exec table zeroZ44 = some zeroZ45 := by decide +kernel
theorem zeroR44 (e : Nat → Nat) : run0 table (clock 0 0 0 0 46 e) (zeroZ44.eval e) = some (zeroZ45.eval e) := by
  simpa only [zeroOp44,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp44 zeroH44 e
def zeroZ46 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp45 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH45 : zeroOp45.exec table zeroZ45 = some zeroZ46 := by decide +kernel
theorem zeroR45 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ45.eval e) = some (zeroZ46.eval e) := by
  simpa only [zeroOp45,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp45 zeroH45 e
def zeroZ47 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp46 : MAction := .steps 61
theorem zeroH46 : zeroOp46.exec table zeroZ46 = some zeroZ47 := by decide +kernel
theorem zeroR46 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ46.eval e) = some (zeroZ47.eval e) := by
  simpa only [zeroOp46,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp46 zeroH46 e

def zeroOp47 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH47 : zeroOp47.exec table zeroZ47 = some zeroZ48 := by decide +kernel
theorem zeroR47 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ47.eval e) = some (zeroZ48.eval e) := by
  simpa only [zeroOp47,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp47 zeroH47 e

theorem zeroPart32 (e : Nat → Nat) : run0 table (clock 75 0 0 0 649 e) (zeroZ32.eval e) = some (zeroZ48.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR32 e) (zeroR33 e)) (clockJoin (zeroR34 e) (zeroR35 e))) (clockJoin (clockJoin (zeroR36 e) (zeroR37 e)) (clockJoin (zeroR38 e) (zeroR39 e)))) (clockJoin (clockJoin (clockJoin (zeroR40 e) (zeroR41 e)) (clockJoin (zeroR42 e) (zeroR43 e))) (clockJoin (clockJoin (zeroR44 e) (zeroR45 e)) (clockJoin (zeroR46 e) (zeroR47 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ81 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp80 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH80 : zeroOp80.exec table zeroZ80 = some zeroZ81 := by decide +kernel
theorem zeroR80 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ80.eval e) = some (zeroZ81.eval e) := by
  simpa only [zeroOp80,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp80 zeroH80 e
def zeroZ82 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp81 : MAction := .steps 61
theorem zeroH81 : zeroOp81.exec table zeroZ81 = some zeroZ82 := by decide +kernel
theorem zeroR81 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ81.eval e) = some (zeroZ82.eval e) := by
  simpa only [zeroOp81,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp81 zeroH81 e
def zeroZ83 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp82 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH82 : zeroOp82.exec table zeroZ82 = some zeroZ83 := by decide +kernel
theorem zeroR82 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ82.eval e) = some (zeroZ83.eval e) := by
  simpa only [zeroOp82,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp82 zeroH82 e
def zeroZ84 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp83 : MAction := .steps 64
theorem zeroH83 : zeroOp83.exec table zeroZ83 = some zeroZ84 := by decide +kernel
theorem zeroR83 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ83.eval e) = some (zeroZ84.eval e) := by
  simpa only [zeroOp83,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp83 zeroH83 e
def zeroZ85 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp84 : MAction := .steps 64
theorem zeroH84 : zeroOp84.exec table zeroZ84 = some zeroZ85 := by decide +kernel
theorem zeroR84 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ84.eval e) = some (zeroZ85.eval e) := by
  simpa only [zeroOp84,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp84 zeroH84 e
def zeroZ86 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp85 : MAction := .steps 64
theorem zeroH85 : zeroOp85.exec table zeroZ85 = some zeroZ86 := by decide +kernel
theorem zeroR85 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ85.eval e) = some (zeroZ86.eval e) := by
  simpa only [zeroOp85,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp85 zeroH85 e
def zeroZ87 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp86 : MAction := .steps 5
theorem zeroH86 : zeroOp86.exec table zeroZ86 = some zeroZ87 := by decide +kernel
theorem zeroR86 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (zeroZ86.eval e) = some (zeroZ87.eval e) := by
  simpa only [zeroOp86,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp86 zeroH86 e
def zeroZ88 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp87 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH87 : zeroOp87.exec table zeroZ87 = some zeroZ88 := by decide +kernel
theorem zeroR87 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ87.eval e) = some (zeroZ88.eval e) := by
  simpa only [zeroOp87,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp87 zeroH87 e
def zeroZ89 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp88 : MAction := .steps 61
theorem zeroH88 : zeroOp88.exec table zeroZ88 = some zeroZ89 := by decide +kernel
theorem zeroR88 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ88.eval e) = some (zeroZ89.eval e) := by
  simpa only [zeroOp88,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp88 zeroH88 e
def zeroZ90 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp89 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH89 : zeroOp89.exec table zeroZ89 = some zeroZ90 := by decide +kernel
theorem zeroR89 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ89.eval e) = some (zeroZ90.eval e) := by
  simpa only [zeroOp89,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp89 zeroH89 e
def zeroZ91 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp90 : MAction := .steps 64
theorem zeroH90 : zeroOp90.exec table zeroZ90 = some zeroZ91 := by decide +kernel
theorem zeroR90 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ90.eval e) = some (zeroZ91.eval e) := by
  simpa only [zeroOp90,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp90 zeroH90 e
def zeroZ92 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp91 : MAction := .steps 64
theorem zeroH91 : zeroOp91.exec table zeroZ91 = some zeroZ92 := by decide +kernel
theorem zeroR91 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ91.eval e) = some (zeroZ92.eval e) := by
  simpa only [zeroOp91,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp91 zeroH91 e
def zeroZ93 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp92 : MAction := .steps 57
theorem zeroH92 : zeroOp92.exec table zeroZ92 = some zeroZ93 := by decide +kernel
theorem zeroR92 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (zeroZ92.eval e) = some (zeroZ93.eval e) := by
  simpa only [zeroOp92,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp92 zeroH92 e
def zeroZ94 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp93 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH93 : zeroOp93.exec table zeroZ93 = some zeroZ94 := by decide +kernel
theorem zeroR93 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ93.eval e) = some (zeroZ94.eval e) := by
  simpa only [zeroOp93,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp93 zeroH93 e
def zeroZ95 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp94 : MAction := .steps 61
theorem zeroH94 : zeroOp94.exec table zeroZ94 = some zeroZ95 := by decide +kernel
theorem zeroR94 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ94.eval e) = some (zeroZ95.eval e) := by
  simpa only [zeroOp94,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp94 zeroH94 e

def zeroOp95 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH95 : zeroOp95.exec table zeroZ95 = some zeroZ96 := by decide +kernel
theorem zeroR95 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ95.eval e) = some (zeroZ96.eval e) := by
  simpa only [zeroOp95,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp95 zeroH95 e

theorem zeroPart80 (e : Nat → Nat) : run0 table (clock 84 0 0 0 565 e) (zeroZ80.eval e) = some (zeroZ96.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR80 e) (zeroR81 e)) (clockJoin (zeroR82 e) (zeroR83 e))) (clockJoin (clockJoin (zeroR84 e) (zeroR85 e)) (clockJoin (zeroR86 e) (zeroR87 e)))) (clockJoin (clockJoin (clockJoin (zeroR88 e) (zeroR89 e)) (clockJoin (zeroR90 e) (zeroR91 e))) (clockJoin (clockJoin (zeroR92 e) (zeroR93 e)) (clockJoin (zeroR94 e) (zeroR95 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

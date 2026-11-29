import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ81 : MZ := ⟨1,(.periodic (b "1110111111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp80 : MAction := .steps 64
theorem zeroH80 : zeroOp80.exec table zeroZ80 = some zeroZ81 := by decide +kernel
theorem zeroR80 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ80.eval e) = some (zeroZ81.eval e) := by
  simpa only [zeroOp80,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp80 zeroH80 e
def zeroZ82 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp81 : MAction := .steps 15
theorem zeroH81 : zeroOp81.exec table zeroZ81 = some zeroZ82 := by decide +kernel
theorem zeroR81 (e : Nat → Nat) : run0 table (clock 0 0 0 0 15 e) (zeroZ81.eval e) = some (zeroZ82.eval e) := by
  simpa only [zeroOp81,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp81 zeroH81 e
def zeroZ83 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp82 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH82 : zeroOp82.exec table zeroZ82 = some zeroZ83 := by decide +kernel
theorem zeroR82 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ82.eval e) = some (zeroZ83.eval e) := by
  simpa only [zeroOp82,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp82 zeroH82 e
def zeroZ84 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp83 : MAction := .steps 64
theorem zeroH83 : zeroOp83.exec table zeroZ83 = some zeroZ84 := by decide +kernel
theorem zeroR83 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ83.eval e) = some (zeroZ84.eval e) := by
  simpa only [zeroOp83,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp83 zeroH83 e
def zeroZ85 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp84 : MAction := .steps 9
theorem zeroH84 : zeroOp84.exec table zeroZ84 = some zeroZ85 := by decide +kernel
theorem zeroR84 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ84.eval e) = some (zeroZ85.eval e) := by
  simpa only [zeroOp84,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp84 zeroH84 e
def zeroZ86 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100111001110011100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp85 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH85 : zeroOp85.exec table zeroZ85 = some zeroZ86 := by decide +kernel
theorem zeroR85 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ85.eval e) = some (zeroZ86.eval e) := by
  simpa only [zeroOp85,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp85 zeroH85 e
def zeroZ87 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp86 : MAction := .steps 64
theorem zeroH86 : zeroOp86.exec table zeroZ86 = some zeroZ87 := by decide +kernel
theorem zeroR86 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ86.eval e) = some (zeroZ87.eval e) := by
  simpa only [zeroOp86,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp86 zeroH86 e
def zeroZ88 : MZ := ⟨5,(.periodic (b "1011110111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp87 : MAction := .steps 64
theorem zeroH87 : zeroOp87.exec table zeroZ87 = some zeroZ88 := by decide +kernel
theorem zeroR87 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ87.eval e) = some (zeroZ88.eval e) := by
  simpa only [zeroOp87,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp87 zeroH87 e
def zeroZ89 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp88 : MAction := .steps 37
theorem zeroH88 : zeroOp88.exec table zeroZ88 = some zeroZ89 := by decide +kernel
theorem zeroR88 (e : Nat → Nat) : run0 table (clock 0 0 0 0 37 e) (zeroZ88.eval e) = some (zeroZ89.eval e) := by
  simpa only [zeroOp88,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp88 zeroH88 e
def zeroZ90 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp89 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH89 : zeroOp89.exec table zeroZ89 = some zeroZ90 := by decide +kernel
theorem zeroR89 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ89.eval e) = some (zeroZ90.eval e) := by
  simpa only [zeroOp89,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp89 zeroH89 e
def zeroZ91 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp90 : MAction := .steps 64
theorem zeroH90 : zeroOp90.exec table zeroZ90 = some zeroZ91 := by decide +kernel
theorem zeroR90 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ90.eval e) = some (zeroZ91.eval e) := by
  simpa only [zeroOp90,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp90 zeroH90 e
def zeroZ92 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp91 : MAction := .steps 9
theorem zeroH91 : zeroOp91.exec table zeroZ91 = some zeroZ92 := by decide +kernel
theorem zeroR91 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ91.eval e) = some (zeroZ92.eval e) := by
  simpa only [zeroOp91,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp91 zeroH91 e
def zeroZ93 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp92 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH92 : zeroOp92.exec table zeroZ92 = some zeroZ93 := by decide +kernel
theorem zeroR92 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ92.eval e) = some (zeroZ93.eval e) := by
  simpa only [zeroOp92,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp92 zeroH92 e
def zeroZ94 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp93 : MAction := .steps 64
theorem zeroH93 : zeroOp93.exec table zeroZ93 = some zeroZ94 := by decide +kernel
theorem zeroR93 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ93.eval e) = some (zeroZ94.eval e) := by
  simpa only [zeroOp93,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp93 zeroH93 e
def zeroZ95 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1101110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp94 : MAction := .steps 64
theorem zeroH94 : zeroOp94.exec table zeroZ94 = some zeroZ95 := by decide +kernel
theorem zeroR94 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ94.eval e) = some (zeroZ95.eval e) := by
  simpa only [zeroOp94,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp94 zeroH94 e

def zeroOp95 : MAction := .steps 27
theorem zeroH95 : zeroOp95.exec table zeroZ95 = some zeroZ96 := by decide +kernel
theorem zeroR95 (e : Nat → Nat) : run0 table (clock 0 0 0 0 27 e) (zeroZ95.eval e) = some (zeroZ96.eval e) := by
  simpa only [zeroOp95,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp95 zeroH95 e

theorem zeroPart80 (e : Nat → Nat) : run0 table (clock 52 0 0 0 545 e) (zeroZ80.eval e) = some (zeroZ96.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR80 e) (zeroR81 e)) (clockJoin (zeroR82 e) (zeroR83 e))) (clockJoin (clockJoin (zeroR84 e) (zeroR85 e)) (clockJoin (zeroR86 e) (zeroR87 e)))) (clockJoin (clockJoin (clockJoin (zeroR88 e) (zeroR89 e)) (clockJoin (zeroR90 e) (zeroR91 e))) (clockJoin (clockJoin (zeroR92 e) (zeroR93 e)) (clockJoin (zeroR94 e) (zeroR95 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

import Raw44Multi594PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ81 : MZ := ⟨1,(.periodic (b "1110111111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp80 : MAction := .steps 64
theorem resetH80 : resetOp80.exec table resetZ80 = some resetZ81 := by decide +kernel
theorem resetR80 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ80.eval e) = some (resetZ81.eval e) := by
  simpa only [resetOp80,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp80 resetH80 e
def resetZ82 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp81 : MAction := .steps 15
theorem resetH81 : resetOp81.exec table resetZ81 = some resetZ82 := by decide +kernel
theorem resetR81 (e : Nat → Nat) : run0 table (clock 0 0 0 0 15 e) (resetZ81.eval e) = some (resetZ82.eval e) := by
  simpa only [resetOp81,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp81 resetH81 e
def resetZ83 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp82 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH82 : resetOp82.exec table resetZ82 = some resetZ83 := by decide +kernel
theorem resetR82 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ82.eval e) = some (resetZ83.eval e) := by
  simpa only [resetOp82,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp82 resetH82 e
def resetZ84 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp83 : MAction := .steps 64
theorem resetH83 : resetOp83.exec table resetZ83 = some resetZ84 := by decide +kernel
theorem resetR83 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ83.eval e) = some (resetZ84.eval e) := by
  simpa only [resetOp83,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp83 resetH83 e
def resetZ85 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp84 : MAction := .steps 9
theorem resetH84 : resetOp84.exec table resetZ84 = some resetZ85 := by decide +kernel
theorem resetR84 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ84.eval e) = some (resetZ85.eval e) := by
  simpa only [resetOp84,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp84 resetH84 e
def resetZ86 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100111001110011100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp85 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "0000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH85 : resetOp85.exec table resetZ85 = some resetZ86 := by decide +kernel
theorem resetR85 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ85.eval e) = some (resetZ86.eval e) := by
  simpa only [resetOp85,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp85 resetH85 e
def resetZ87 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11100111001110000011100111000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp86 : MAction := .steps 64
theorem resetH86 : resetOp86.exec table resetZ86 = some resetZ87 := by decide +kernel
theorem resetR86 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ86.eval e) = some (resetZ87.eval e) := by
  simpa only [resetOp86,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp86 resetH86 e
def resetZ88 : MZ := ⟨5,(.periodic (b "1011110111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000001110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp87 : MAction := .steps 64
theorem resetH87 : resetOp87.exec table resetZ87 = some resetZ88 := by decide +kernel
theorem resetR87 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ87.eval e) = some (resetZ88.eval e) := by
  simpa only [resetOp87,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp87 resetH87 e
def resetZ89 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp88 : MAction := .steps 37
theorem resetH88 : resetOp88.exec table resetZ88 = some resetZ89 := by decide +kernel
theorem resetR88 (e : Nat → Nat) : run0 table (clock 0 0 0 0 37 e) (resetZ88.eval e) = some (resetZ89.eval e) := by
  simpa only [resetOp88,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp88 resetH88 e
def resetZ90 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp89 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH89 : resetOp89.exec table resetZ89 = some resetZ90 := by decide +kernel
theorem resetR89 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ89.eval e) = some (resetZ90.eval e) := by
  simpa only [resetOp89,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp89 resetH89 e
def resetZ91 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp90 : MAction := .steps 64
theorem resetH90 : resetOp90.exec table resetZ90 = some resetZ91 := by decide +kernel
theorem resetR90 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ90.eval e) = some (resetZ91.eval e) := by
  simpa only [resetOp90,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp90 resetH90 e
def resetZ92 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp91 : MAction := .steps 9
theorem resetH91 : resetOp91.exec table resetZ91 = some resetZ92 := by decide +kernel
theorem resetR91 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ91.eval e) = some (resetZ92.eval e) := by
  simpa only [resetOp91,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp91 resetH91 e
def resetZ93 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp92 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH92 : resetOp92.exec table resetZ92 = some resetZ93 := by decide +kernel
theorem resetR92 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ92.eval e) = some (resetZ93.eval e) := by
  simpa only [resetOp92,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp92 resetH92 e
def resetZ94 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110001110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp93 : MAction := .steps 64
theorem resetH93 : resetOp93.exec table resetZ93 = some resetZ94 := by decide +kernel
theorem resetR93 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ93.eval e) = some (resetZ94.eval e) := by
  simpa only [resetOp93,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp93 resetH93 e
def resetZ95 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1101110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp94 : MAction := .steps 64
theorem resetH94 : resetOp94.exec table resetZ94 = some resetZ95 := by decide +kernel
theorem resetR94 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ94.eval e) = some (resetZ95.eval e) := by
  simpa only [resetOp94,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp94 resetH94 e

def resetOp95 : MAction := .steps 27
theorem resetH95 : resetOp95.exec table resetZ95 = some resetZ96 := by decide +kernel
theorem resetR95 (e : Nat → Nat) : run0 table (clock 0 0 0 0 27 e) (resetZ95.eval e) = some (resetZ96.eval e) := by
  simpa only [resetOp95,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp95 resetH95 e

theorem resetPart80 (e : Nat → Nat) : run0 table (clock 52 0 0 0 545 e) (resetZ80.eval e) = some (resetZ96.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR80 e) (resetR81 e)) (clockJoin (resetR82 e) (resetR83 e))) (clockJoin (clockJoin (resetR84 e) (resetR85 e)) (clockJoin (resetR86 e) (resetR87 e)))) (clockJoin (clockJoin (clockJoin (resetR88 e) (resetR89 e)) (clockJoin (resetR90 e) (resetR91 e))) (clockJoin (clockJoin (resetR92 e) (resetR93 e)) (clockJoin (resetR94 e) (resetR95 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

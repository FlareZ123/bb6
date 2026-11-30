import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ81 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111101100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp80 : MAction := .steps 64
theorem decH80 : decOp80.exec table decZ80 = some decZ81 := by decide +kernel
theorem decR80 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ80.eval e) = some (decZ81.eval e) := by
  simpa only [decOp80,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp80 decH80 e
def decZ82 : MZ := ⟨2,(.periodic (b "011011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp81 : MAction := .steps 64
theorem decH81 : decOp81.exec table decZ81 = some decZ82 := by decide +kernel
theorem decR81 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ81.eval e) = some (decZ82.eval e) := by
  simpa only [decOp81,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp81 decH81 e
def decZ83 : MZ := ⟨4,(.periodic (b "1111101111111011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "101001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp82 : MAction := .steps 64
theorem decH82 : decOp82.exec table decZ82 = some decZ83 := by decide +kernel
theorem decR82 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ82.eval e) = some (decZ83.eval e) := by
  simpa only [decOp82,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp82 decH82 e
def decZ84 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp83 : MAction := .steps 57
theorem decH83 : decOp83.exec table decZ83 = some decZ84 := by decide +kernel
theorem decR83 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (decZ83.eval e) = some (decZ84.eval e) := by
  simpa only [decOp83,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp83 decH83 e
def decZ85 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp84 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH84 : decOp84.exec table decZ84 = some decZ85 := by decide +kernel
theorem decR84 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ84.eval e) = some (decZ85.eval e) := by
  simpa only [decOp84,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp84 decH84 e
def decZ86 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp85 : MAction := .steps 61
theorem decH85 : decOp85.exec table decZ85 = some decZ86 := by decide +kernel
theorem decR85 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ85.eval e) = some (decZ86.eval e) := by
  simpa only [decOp85,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp85 decH85 e
def decZ87 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp86 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH86 : decOp86.exec table decZ86 = some decZ87 := by decide +kernel
theorem decR86 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ86.eval e) = some (decZ87.eval e) := by
  simpa only [decOp86,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp86 decH86 e
def decZ88 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111000001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp87 : MAction := .steps 64
theorem decH87 : decOp87.exec table decZ87 = some decZ88 := by decide +kernel
theorem decR87 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ87.eval e) = some (decZ88.eval e) := by
  simpa only [decOp87,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp87 decH87 e
def decZ89 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110001110011100000111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp88 : MAction := .steps 64
theorem decH88 : decOp88.exec table decZ88 = some decZ89 := by decide +kernel
theorem decR88 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ88.eval e) = some (decZ89.eval e) := by
  simpa only [decOp88,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp88 decH88 e
def decZ90 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp89 : MAction := .steps 64
theorem decH89 : decOp89.exec table decZ89 = some decZ90 := by decide +kernel
theorem decR89 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ89.eval e) = some (decZ90.eval e) := by
  simpa only [decOp89,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp89 decH89 e
def decZ91 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp90 : MAction := .steps 5
theorem decH90 : decOp90.exec table decZ90 = some decZ91 := by decide +kernel
theorem decR90 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (decZ90.eval e) = some (decZ91.eval e) := by
  simpa only [decOp90,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp90 decH90 e
def decZ92 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp91 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH91 : decOp91.exec table decZ91 = some decZ92 := by decide +kernel
theorem decR91 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ91.eval e) = some (decZ92.eval e) := by
  simpa only [decOp91,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp91 decH91 e
def decZ93 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp92 : MAction := .steps 61
theorem decH92 : decOp92.exec table decZ92 = some decZ93 := by decide +kernel
theorem decR92 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ92.eval e) = some (decZ93.eval e) := by
  simpa only [decOp92,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp92 decH92 e
def decZ94 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp93 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH93 : decOp93.exec table decZ93 = some decZ94 := by decide +kernel
theorem decR93 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ93.eval e) = some (decZ94.eval e) := by
  simpa only [decOp93,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp93 decH93 e
def decZ95 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111000111001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp94 : MAction := .steps 64
theorem decH94 : decOp94.exec table decZ94 = some decZ95 := by decide +kernel
theorem decR94 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ94.eval e) = some (decZ95.eval e) := by
  simpa only [decOp94,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp94 decH94 e

def decOp95 : MAction := .steps 64
theorem decH95 : decOp95.exec table decZ95 = some decZ96 := by decide +kernel
theorem decR95 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ95.eval e) = some (decZ96.eval e) := by
  simpa only [decOp95,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp95 decH95 e

theorem decPart80 (e : Nat → Nat) : run0 table (clock 56 0 0 0 696 e) (decZ80.eval e) = some (decZ96.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR80 e) (decR81 e)) (clockJoin (decR82 e) (decR83 e))) (clockJoin (clockJoin (decR84 e) (decR85 e)) (clockJoin (decR86 e) (decR87 e)))) (clockJoin (clockJoin (clockJoin (decR88 e) (decR89 e)) (clockJoin (decR90 e) (decR91 e))) (clockJoin (clockJoin (decR92 e) (decR93 e)) (clockJoin (decR94 e) (decR95 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

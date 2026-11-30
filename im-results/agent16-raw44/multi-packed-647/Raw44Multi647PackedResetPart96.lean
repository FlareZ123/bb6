import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ97 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp96 : MAction := .steps 64
theorem resetH96 : resetOp96.exec table resetZ96 = some resetZ97 := by decide +kernel
theorem resetR96 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ96.eval e) = some (resetZ97.eval e) := by
  simpa only [resetOp96,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp96 resetH96 e
def resetZ98 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp97 : MAction := .steps 64
theorem resetH97 : resetOp97.exec table resetZ97 = some resetZ98 := by decide +kernel
theorem resetR97 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ97.eval e) = some (resetZ98.eval e) := by
  simpa only [resetOp97,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp97 resetH97 e
def resetZ99 : MZ := ⟨5,(.periodic (b "1011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011111111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp98 : MAction := .steps 64
theorem resetH98 : resetOp98.exec table resetZ98 = some resetZ99 := by decide +kernel
theorem resetR98 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ98.eval e) = some (resetZ99.eval e) := by
  simpa only [resetOp98,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp98 resetH98 e
def resetZ100 : MZ := ⟨4,(.periodic (b "1111101111111011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1010011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp99 : MAction := .steps 64
theorem resetH99 : resetOp99.exec table resetZ99 = some resetZ100 := by decide +kernel
theorem resetR99 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ99.eval e) = some (resetZ100.eval e) := by
  simpa only [resetOp99,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp99 resetH99 e
def resetZ101 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp100 : MAction := .steps 57
theorem resetH100 : resetOp100.exec table resetZ100 = some resetZ101 := by decide +kernel
theorem resetR100 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (resetZ100.eval e) = some (resetZ101.eval e) := by
  simpa only [resetOp100,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp100 resetH100 e
def resetZ102 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp101 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH101 : resetOp101.exec table resetZ101 = some resetZ102 := by decide +kernel
theorem resetR101 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ101.eval e) = some (resetZ102.eval e) := by
  simpa only [resetOp101,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp101 resetH101 e
def resetZ103 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp102 : MAction := .steps 61
theorem resetH102 : resetOp102.exec table resetZ102 = some resetZ103 := by decide +kernel
theorem resetR102 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ102.eval e) = some (resetZ103.eval e) := by
  simpa only [resetOp102,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp102 resetH102 e
def resetZ104 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp103 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH103 : resetOp103.exec table resetZ103 = some resetZ104 := by decide +kernel
theorem resetR103 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ103.eval e) = some (resetZ104.eval e) := by
  simpa only [resetOp103,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp103 resetH103 e
def resetZ105 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp104 : MAction := .steps 64
theorem resetH104 : resetOp104.exec table resetZ104 = some resetZ105 := by decide +kernel
theorem resetR104 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ104.eval e) = some (resetZ105.eval e) := by
  simpa only [resetOp104,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp104 resetH104 e
def resetZ106 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp105 : MAction := .steps 64
theorem resetH105 : resetOp105.exec table resetZ105 = some resetZ106 := by decide +kernel
theorem resetR105 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ105.eval e) = some (resetZ106.eval e) := by
  simpa only [resetOp105,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp105 resetH105 e
def resetZ107 : MZ := ⟨1,(.periodic (b "10111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp106 : MAction := .steps 64
theorem resetH106 : resetOp106.exec table resetZ106 = some resetZ107 := by decide +kernel
theorem resetR106 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ106.eval e) = some (resetZ107.eval e) := by
  simpa only [resetOp106,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp106 resetH106 e
def resetZ108 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp107 : MAction := .steps 17
theorem resetH107 : resetOp107.exec table resetZ107 = some resetZ108 := by decide +kernel
theorem resetR107 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (resetZ107.eval e) = some (resetZ108.eval e) := by
  simpa only [resetOp107,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp107 resetH107 e
def resetZ109 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp108 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH108 : resetOp108.exec table resetZ108 = some resetZ109 := by decide +kernel
theorem resetR108 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ108.eval e) = some (resetZ109.eval e) := by
  simpa only [resetOp108,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp108 resetH108 e
def resetZ110 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp109 : MAction := .steps 61
theorem resetH109 : resetOp109.exec table resetZ109 = some resetZ110 := by decide +kernel
theorem resetR109 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ109.eval e) = some (resetZ110.eval e) := by
  simpa only [resetOp109,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp109 resetH109 e
def resetZ111 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp110 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH110 : resetOp110.exec table resetZ110 = some resetZ111 := by decide +kernel
theorem resetR110 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ110.eval e) = some (resetZ111.eval e) := by
  simpa only [resetOp110,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp110 resetH110 e

def resetOp111 : MAction := .steps 64
theorem resetH111 : resetOp111.exec table resetZ111 = some resetZ112 := by decide +kernel
theorem resetR111 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ111.eval e) = some (resetZ112.eval e) := by
  simpa only [resetOp111,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp111 resetH111 e

theorem resetPart96 (e : Nat → Nat) : run0 table (clock 56 0 0 0 708 e) (resetZ96.eval e) = some (resetZ112.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR96 e) (resetR97 e)) (clockJoin (resetR98 e) (resetR99 e))) (clockJoin (clockJoin (resetR100 e) (resetR101 e)) (clockJoin (resetR102 e) (resetR103 e)))) (clockJoin (clockJoin (clockJoin (resetR104 e) (resetR105 e)) (clockJoin (resetR106 e) (resetR107 e))) (clockJoin (clockJoin (resetR108 e) (resetR109 e)) (clockJoin (resetR110 e) (resetR111 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

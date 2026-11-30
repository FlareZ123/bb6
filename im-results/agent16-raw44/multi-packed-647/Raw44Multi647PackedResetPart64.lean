import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ65 : MZ := ⟨0,(.periodic (b "0101111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp64 : MAction := .steps 64
theorem resetH64 : resetOp64.exec table resetZ64 = some resetZ65 := by decide +kernel
theorem resetR64 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ64.eval e) = some (resetZ65.eval e) := by
  simpa only [resetOp64,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp64 resetH64 e
def resetZ66 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp65 : MAction := .steps 57
theorem resetH65 : resetOp65.exec table resetZ65 = some resetZ66 := by decide +kernel
theorem resetR65 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (resetZ65.eval e) = some (resetZ66.eval e) := by
  simpa only [resetOp65,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp65 resetH65 e
def resetZ67 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp66 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH66 : resetOp66.exec table resetZ66 = some resetZ67 := by decide +kernel
theorem resetR66 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ66.eval e) = some (resetZ67.eval e) := by
  simpa only [resetOp66,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp66 resetH66 e
def resetZ68 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp67 : MAction := .steps 61
theorem resetH67 : resetOp67.exec table resetZ67 = some resetZ68 := by decide +kernel
theorem resetR67 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ67.eval e) = some (resetZ68.eval e) := by
  simpa only [resetOp67,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp67 resetH67 e
def resetZ69 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp68 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH68 : resetOp68.exec table resetZ68 = some resetZ69 := by decide +kernel
theorem resetR68 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ68.eval e) = some (resetZ69.eval e) := by
  simpa only [resetOp68,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp68 resetH68 e
def resetZ70 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp69 : MAction := .steps 64
theorem resetH69 : resetOp69.exec table resetZ69 = some resetZ70 := by decide +kernel
theorem resetR69 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ69.eval e) = some (resetZ70.eval e) := by
  simpa only [resetOp69,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp69 resetH69 e
def resetZ71 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp70 : MAction := .steps 64
theorem resetH70 : resetOp70.exec table resetZ70 = some resetZ71 := by decide +kernel
theorem resetR70 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ70.eval e) = some (resetZ71.eval e) := by
  simpa only [resetOp70,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp70 resetH70 e
def resetZ72 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp71 : MAction := .steps 29
theorem resetH71 : resetOp71.exec table resetZ71 = some resetZ72 := by decide +kernel
theorem resetR71 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (resetZ71.eval e) = some (resetZ72.eval e) := by
  simpa only [resetOp71,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp71 resetH71 e
def resetZ73 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp72 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH72 : resetOp72.exec table resetZ72 = some resetZ73 := by decide +kernel
theorem resetR72 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ72.eval e) = some (resetZ73.eval e) := by
  simpa only [resetOp72,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp72 resetH72 e
def resetZ74 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp73 : MAction := .steps 61
theorem resetH73 : resetOp73.exec table resetZ73 = some resetZ74 := by decide +kernel
theorem resetR73 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ73.eval e) = some (resetZ74.eval e) := by
  simpa only [resetOp73,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp73 resetH73 e
def resetZ75 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp74 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH74 : resetOp74.exec table resetZ74 = some resetZ75 := by decide +kernel
theorem resetR74 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ74.eval e) = some (resetZ75.eval e) := by
  simpa only [resetOp74,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp74 resetH74 e
def resetZ76 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp75 : MAction := .steps 64
theorem resetH75 : resetOp75.exec table resetZ75 = some resetZ76 := by decide +kernel
theorem resetR75 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ75.eval e) = some (resetZ76.eval e) := by
  simpa only [resetOp75,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp75 resetH75 e
def resetZ77 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp76 : MAction := .steps 64
theorem resetH76 : resetOp76.exec table resetZ76 = some resetZ77 := by decide +kernel
theorem resetR76 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ76.eval e) = some (resetZ77.eval e) := by
  simpa only [resetOp76,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp76 resetH76 e
def resetZ78 : MZ := ⟨2,(.periodic (b "011011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111111101110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp77 : MAction := .steps 64
theorem resetH77 : resetOp77.exec table resetZ77 = some resetZ78 := by decide +kernel
theorem resetR77 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ77.eval e) = some (resetZ78.eval e) := by
  simpa only [resetOp77,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp77 resetH77 e
def resetZ79 : MZ := ⟨4,(.periodic (b "1111101111111011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1010011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp78 : MAction := .steps 64
theorem resetH78 : resetOp78.exec table resetZ78 = some resetZ79 := by decide +kernel
theorem resetR78 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ78.eval e) = some (resetZ79.eval e) := by
  simpa only [resetOp78,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp78 resetH78 e

def resetOp79 : MAction := .steps 57
theorem resetH79 : resetOp79.exec table resetZ79 = some resetZ80 := by decide +kernel
theorem resetR79 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (resetZ79.eval e) = some (resetZ80.eval e) := by
  simpa only [resetOp79,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp79 resetH79 e

theorem resetPart64 (e : Nat → Nat) : run0 table (clock 56 0 0 0 713 e) (resetZ64.eval e) = some (resetZ80.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR64 e) (resetR65 e)) (clockJoin (resetR66 e) (resetR67 e))) (clockJoin (clockJoin (resetR68 e) (resetR69 e)) (clockJoin (resetR70 e) (resetR71 e)))) (clockJoin (clockJoin (clockJoin (resetR72 e) (resetR73 e)) (clockJoin (resetR74 e) (resetR75 e))) (clockJoin (clockJoin (resetR76 e) (resetR77 e)) (clockJoin (resetR78 e) (resetR79 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

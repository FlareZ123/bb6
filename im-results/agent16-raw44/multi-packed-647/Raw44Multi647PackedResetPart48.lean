import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ49 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp48 : MAction := .steps 64
theorem resetH48 : resetOp48.exec table resetZ48 = some resetZ49 := by decide +kernel
theorem resetR48 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ48.eval e) = some (resetZ49.eval e) := by
  simpa only [resetOp48,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp48 resetH48 e
def resetZ50 : MZ := ⟨1,(.periodic (b "111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp49 : MAction := .steps 64
theorem resetH49 : resetOp49.exec table resetZ49 = some resetZ50 := by decide +kernel
theorem resetR49 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ49.eval e) = some (resetZ50.eval e) := by
  simpa only [resetOp49,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp49 resetH49 e
def resetZ51 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp50 : MAction := .steps 1
theorem resetH50 : resetOp50.exec table resetZ50 = some resetZ51 := by decide +kernel
theorem resetR50 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ50.eval e) = some (resetZ51.eval e) := by
  simpa only [resetOp50,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp50 resetH50 e
def resetZ52 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp51 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH51 : resetOp51.exec table resetZ51 = some resetZ52 := by decide +kernel
theorem resetR51 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ51.eval e) = some (resetZ52.eval e) := by
  simpa only [resetOp51,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp51 resetH51 e
def resetZ53 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp52 : MAction := .steps 61
theorem resetH52 : resetOp52.exec table resetZ52 = some resetZ53 := by decide +kernel
theorem resetR52 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ52.eval e) = some (resetZ53.eval e) := by
  simpa only [resetOp52,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp52 resetH52 e
def resetZ54 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp53 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH53 : resetOp53.exec table resetZ53 = some resetZ54 := by decide +kernel
theorem resetR53 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ53.eval e) = some (resetZ54.eval e) := by
  simpa only [resetOp53,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp53 resetH53 e
def resetZ55 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp54 : MAction := .steps 64
theorem resetH54 : resetOp54.exec table resetZ54 = some resetZ55 := by decide +kernel
theorem resetR54 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ54.eval e) = some (resetZ55.eval e) := by
  simpa only [resetOp54,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp54 resetH54 e
def resetZ56 : MZ := ⟨5,(.periodic (b "11110101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp55 : MAction := .steps 64
theorem resetH55 : resetOp55.exec table resetZ55 = some resetZ56 := by decide +kernel
theorem resetR55 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ55.eval e) = some (resetZ56.eval e) := by
  simpa only [resetOp55,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp55 resetH55 e
def resetZ57 : MZ := ⟨2,(.periodic (b "011011110111101111111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp56 : MAction := .steps 64
theorem resetH56 : resetOp56.exec table resetZ56 = some resetZ57 := by decide +kernel
theorem resetR56 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ56.eval e) = some (resetZ57.eval e) := by
  simpa only [resetOp56,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp56 resetH56 e
def resetZ58 : MZ := ⟨4,(.periodic (b "11111011110101111011110111101111111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "101100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp57 : MAction := .steps 64
theorem resetH57 : resetOp57.exec table resetZ57 = some resetZ58 := by decide +kernel
theorem resetR57 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ57.eval e) = some (resetZ58.eval e) := by
  simpa only [resetOp57,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp57 resetH57 e
def resetZ59 : MZ := ⟨1,(.periodic (b "11110111101111111011110111101111111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp58 : MAction := .steps 64
theorem resetH58 : resetOp58.exec table resetZ58 = some resetZ59 := by decide +kernel
theorem resetR58 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ58.eval e) = some (resetZ59.eval e) := by
  simpa only [resetOp58,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp58 resetH58 e
def resetZ60 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp59 : MAction := .steps 53
theorem resetH59 : resetOp59.exec table resetZ59 = some resetZ60 := by decide +kernel
theorem resetR59 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (resetZ59.eval e) = some (resetZ60.eval e) := by
  simpa only [resetOp59,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp59 resetH59 e
def resetZ61 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp60 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH60 : resetOp60.exec table resetZ60 = some resetZ61 := by decide +kernel
theorem resetR60 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ60.eval e) = some (resetZ61.eval e) := by
  simpa only [resetOp60,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp60 resetH60 e
def resetZ62 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp61 : MAction := .steps 61
theorem resetH61 : resetOp61.exec table resetZ61 = some resetZ62 := by decide +kernel
theorem resetR61 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ61.eval e) = some (resetZ62.eval e) := by
  simpa only [resetOp61,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp61 resetH61 e
def resetZ63 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp62 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH62 : resetOp62.exec table resetZ62 = some resetZ63 := by decide +kernel
theorem resetR62 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ62.eval e) = some (resetZ63.eval e) := by
  simpa only [resetOp62,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp62 resetH62 e

def resetOp63 : MAction := .steps 64
theorem resetH63 : resetOp63.exec table resetZ63 = some resetZ64 := by decide +kernel
theorem resetR63 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ63.eval e) = some (resetZ64.eval e) := by
  simpa only [resetOp63,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp63 resetH63 e

theorem resetPart48 (e : Nat → Nat) : run0 table (clock 56 0 0 0 688 e) (resetZ48.eval e) = some (resetZ64.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR48 e) (resetR49 e)) (clockJoin (resetR50 e) (resetR51 e))) (clockJoin (clockJoin (resetR52 e) (resetR53 e)) (clockJoin (resetR54 e) (resetR55 e)))) (clockJoin (clockJoin (clockJoin (resetR56 e) (resetR57 e)) (clockJoin (resetR58 e) (resetR59 e))) (clockJoin (clockJoin (resetR60 e) (resetR61 e)) (clockJoin (resetR62 e) (resetR63 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

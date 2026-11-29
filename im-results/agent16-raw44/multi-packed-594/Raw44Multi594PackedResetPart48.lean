import Raw44Multi594PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ49 : MZ := ⟨2,(.periodic (b "0110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "1111110011100011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp48 : MAction := .steps 64
theorem resetH48 : resetOp48.exec table resetZ48 = some resetZ49 := by decide +kernel
theorem resetR48 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ48.eval e) = some (resetZ49.eval e) := by
  simpa only [resetOp48,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp48 resetH48 e
def resetZ50 : MZ := ⟨1,(.periodic (b "11101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp49 : MAction := .steps 50
theorem resetH49 : resetOp49.exec table resetZ49 = some resetZ50 := by decide +kernel
theorem resetR49 (e : Nat → Nat) : run0 table (clock 0 0 0 0 50 e) (resetZ49.eval e) = some (resetZ50.eval e) := by
  simpa only [resetOp49,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp49 resetH49 e
def resetZ51 : MZ := ⟨1,(.lit (b "1110111101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp50 : MAction := .left (b "11101111011110111101111011110") (b "") (b "11110") (b "01110") (.lit (b "11")) (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH50 : resetOp50.exec table resetZ50 = some resetZ51 := by decide +kernel
theorem resetR50 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ50.eval e) = some (resetZ51.eval e) := by
  simpa only [resetOp50,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp50 resetH50 e
def resetZ52 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "11100111001110011100111001110") (b "01110") 0 (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp51 : MAction := .steps 63
theorem resetH51 : resetOp51.exec table resetZ51 = some resetZ52 := by decide +kernel
theorem resetR51 (e : Nat → Nat) : run0 table (clock 0 0 0 0 63 e) (resetZ51.eval e) = some (resetZ52.eval e) := by
  simpa only [resetOp51,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp51 resetH51 e
def resetZ53 : MZ := ⟨5,(.periodic (b "1") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp52 : MAction := .right (b "1") (b "11100111001110011100111001110") (b "01110") (b "01111") (.lit (b "011")) (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH52 : resetOp52.exec table resetZ52 = some resetZ53 := by decide +kernel
theorem resetR52 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ52.eval e) = some (resetZ53.eval e) := by
  simpa only [resetOp52,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp52 resetH52 e
def resetZ54 : MZ := ⟨3,(.periodic (b "1011011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp53 : MAction := .steps 64
theorem resetH53 : resetOp53.exec table resetZ53 = some resetZ54 := by decide +kernel
theorem resetR53 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ53.eval e) = some (resetZ54.eval e) := by
  simpa only [resetOp53,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp53 resetH53 e
def resetZ55 : MZ := ⟨1,(.periodic (b "1011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp54 : MAction := .steps 64
theorem resetH54 : resetOp54.exec table resetZ54 = some resetZ55 := by decide +kernel
theorem resetR54 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ54.eval e) = some (resetZ55.eval e) := by
  simpa only [resetOp54,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp54 resetH54 e
def resetZ56 : MZ := ⟨2,(.periodic (b "011010101011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp55 : MAction := .steps 64
theorem resetH55 : resetOp55.exec table resetZ55 = some resetZ56 := by decide +kernel
theorem resetR55 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ55.eval e) = some (resetZ56.eval e) := by
  simpa only [resetOp55,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp55 resetH55 e
def resetZ57 : MZ := ⟨1,(.periodic (b "1011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp56 : MAction := .steps 64
theorem resetH56 : resetOp56.exec table resetZ56 = some resetZ57 := by decide +kernel
theorem resetR56 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ56.eval e) = some (resetZ57.eval e) := by
  simpa only [resetOp56,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp56 resetH56 e
def resetZ58 : MZ := ⟨3,(.periodic (b "011111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp57 : MAction := .steps 64
theorem resetH57 : resetOp57.exec table resetZ57 = some resetZ58 := by decide +kernel
theorem resetR57 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ57.eval e) = some (resetZ58.eval e) := by
  simpa only [resetOp57,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp57 resetH57 e
def resetZ59 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp58 : MAction := .steps 14
theorem resetH58 : resetOp58.exec table resetZ58 = some resetZ59 := by decide +kernel
theorem resetR58 (e : Nat → Nat) : run0 table (clock 0 0 0 0 14 e) (resetZ58.eval e) = some (resetZ59.eval e) := by
  simpa only [resetOp58,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp58 resetH58 e
def resetZ60 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp59 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH59 : resetOp59.exec table resetZ59 = some resetZ60 := by decide +kernel
theorem resetR59 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ59.eval e) = some (resetZ60.eval e) := by
  simpa only [resetOp59,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp59 resetH59 e
def resetZ61 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp60 : MAction := .steps 64
theorem resetH60 : resetOp60.exec table resetZ60 = some resetZ61 := by decide +kernel
theorem resetR60 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ60.eval e) = some (resetZ61.eval e) := by
  simpa only [resetOp60,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp60 resetH60 e
def resetZ62 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp61 : MAction := .steps 1
theorem resetH61 : resetOp61.exec table resetZ61 = some resetZ62 := by decide +kernel
theorem resetR61 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ61.eval e) = some (resetZ62.eval e) := by
  simpa only [resetOp61,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp61 resetH61 e
def resetZ63 : MZ := ⟨0,(.periodic (b "1") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "110011100111001110011100111000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp62 : MAction := .right (b "1") (b "11001110011100111001110011100") (b "11100") (b "10111") (.lit (b "1011")) (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem resetH62 : resetOp62.exec table resetZ62 = some resetZ63 := by decide +kernel
theorem resetR62 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ62.eval e) = some (resetZ63.eval e) := by
  simpa only [resetOp62,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp62 resetH62 e

def resetOp63 : MAction := .steps 64
theorem resetH63 : resetOp63.exec table resetZ63 = some resetZ64 := by decide +kernel
theorem resetR63 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ63.eval e) = some (resetZ64.eval e) := by
  simpa only [resetOp63,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp63 resetH63 e

theorem resetPart48 (e : Nat → Nat) : run0 table (clock 52 0 0 0 640 e) (resetZ48.eval e) = some (resetZ64.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR48 e) (resetR49 e)) (clockJoin (resetR50 e) (resetR51 e))) (clockJoin (clockJoin (resetR52 e) (resetR53 e)) (clockJoin (resetR54 e) (resetR55 e)))) (clockJoin (clockJoin (clockJoin (resetR56 e) (resetR57 e)) (clockJoin (resetR58 e) (resetR59 e))) (clockJoin (clockJoin (resetR60 e) (resetR61 e)) (clockJoin (resetR62 e) (resetR63 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

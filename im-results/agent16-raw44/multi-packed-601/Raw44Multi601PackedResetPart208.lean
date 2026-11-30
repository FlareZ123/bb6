import Raw44Multi601PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ209 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp208 : MAction := .steps 64
theorem resetH208 : resetOp208.exec table resetZ208 = some resetZ209 := by decide +kernel
theorem resetR208 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ208.eval e) = some (resetZ209.eval e) := by
  simpa only [resetOp208,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp208 resetH208 e
def resetZ210 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp209 : MAction := .steps 1
theorem resetH209 : resetOp209.exec table resetZ209 = some resetZ210 := by decide +kernel
theorem resetR209 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ209.eval e) = some (resetZ210.eval e) := by
  simpa only [resetOp209,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp209 resetH209 e
def resetZ211 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp210 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "1110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 21
theorem resetH210 : resetOp210.exec table resetZ210 = some resetZ211 := by decide +kernel
theorem resetR210 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ210.eval e) = some (resetZ211.eval e) := by
  simpa only [resetOp210,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp210 resetH210 e
def resetZ212 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp211 : MAction := .steps 64
theorem resetH211 : resetOp211.exec table resetZ211 = some resetZ212 := by decide +kernel
theorem resetR211 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ211.eval e) = some (resetZ212.eval e) := by
  simpa only [resetOp211,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp211 resetH211 e
def resetZ213 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp212 : MAction := .steps 64
theorem resetH212 : resetOp212.exec table resetZ212 = some resetZ213 := by decide +kernel
theorem resetR212 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ212.eval e) = some (resetZ213.eval e) := by
  simpa only [resetOp212,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp212 resetH212 e
def resetZ214 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "10011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp213 : MAction := .steps 64
theorem resetH213 : resetOp213.exec table resetZ213 = some resetZ214 := by decide +kernel
theorem resetR213 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ213.eval e) = some (resetZ214.eval e) := by
  simpa only [resetOp213,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp213 resetH213 e
def resetZ215 : MZ := ⟨1,(.periodic (b "101111011110111110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "01110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp214 : MAction := .steps 64
theorem resetH214 : resetOp214.exec table resetZ214 = some resetZ215 := by decide +kernel
theorem resetR214 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ214.eval e) = some (resetZ215.eval e) := by
  simpa only [resetOp214,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp214 resetH214 e
def resetZ216 : MZ := ⟨1,(.periodic (b "101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp215 : MAction := .steps 64
theorem resetH215 : resetOp215.exec table resetZ215 = some resetZ216 := by decide +kernel
theorem resetR215 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ215.eval e) = some (resetZ216.eval e) := by
  simpa only [resetOp215,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp215 resetH215 e
def resetZ217 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp216 : MAction := .steps 15
theorem resetH216 : resetOp216.exec table resetZ216 = some resetZ217 := by decide +kernel
theorem resetR216 (e : Nat → Nat) : run0 table (clock 0 0 0 0 15 e) (resetZ216.eval e) = some (resetZ217.eval e) := by
  simpa only [resetOp216,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp216 resetH216 e
def resetZ218 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp217 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH217 : resetOp217.exec table resetZ217 = some resetZ218 := by decide +kernel
theorem resetR217 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ217.eval e) = some (resetZ218.eval e) := by
  simpa only [resetOp217,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp217 resetH217 e
def resetZ219 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp218 : MAction := .steps 64
theorem resetH218 : resetOp218.exec table resetZ218 = some resetZ219 := by decide +kernel
theorem resetR218 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ218.eval e) = some (resetZ219.eval e) := by
  simpa only [resetOp218,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp218 resetH218 e
def resetZ220 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp219 : MAction := .steps 1
theorem resetH219 : resetOp219.exec table resetZ219 = some resetZ220 := by decide +kernel
theorem resetR219 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ219.eval e) = some (resetZ220.eval e) := by
  simpa only [resetOp219,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp219 resetH219 e
def resetZ221 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp220 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 21
theorem resetH220 : resetOp220.exec table resetZ220 = some resetZ221 := by decide +kernel
theorem resetR220 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ220.eval e) = some (resetZ221.eval e) := by
  simpa only [resetOp220,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp220 resetH220 e
def resetZ222 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp221 : MAction := .steps 64
theorem resetH221 : resetOp221.exec table resetZ221 = some resetZ222 := by decide +kernel
theorem resetR221 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ221.eval e) = some (resetZ222.eval e) := by
  simpa only [resetOp221,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp221 resetH221 e
def resetZ223 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp222 : MAction := .steps 64
theorem resetH222 : resetOp222.exec table resetZ222 = some resetZ223 := by decide +kernel
theorem resetR222 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ222.eval e) = some (resetZ223.eval e) := by
  simpa only [resetOp222,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp222 resetH222 e

def resetOp223 : MAction := .steps 64
theorem resetH223 : resetOp223.exec table resetZ223 = some resetZ224 := by decide +kernel
theorem resetR223 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ223.eval e) = some (resetZ224.eval e) := by
  simpa only [resetOp223,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp223 resetH223 e

theorem resetPart208 (e : Nat → Nat) : run0 table (clock 51 0 0 0 657 e) (resetZ208.eval e) = some (resetZ224.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR208 e) (resetR209 e)) (clockJoin (resetR210 e) (resetR211 e))) (clockJoin (clockJoin (resetR212 e) (resetR213 e)) (clockJoin (resetR214 e) (resetR215 e)))) (clockJoin (clockJoin (clockJoin (resetR216 e) (resetR217 e)) (clockJoin (resetR218 e) (resetR219 e))) (clockJoin (clockJoin (resetR220 e) (resetR221 e)) (clockJoin (resetR222 e) (resetR223 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

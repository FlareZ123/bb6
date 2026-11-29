import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ209 : MZ := ⟨0,(.periodic (b "01011111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp208 : MAction := .steps 64
theorem decH208 : decOp208.exec table decZ208 = some decZ209 := by decide +kernel
theorem decR208 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ208.eval e) = some (decZ209.eval e) := by
  simpa only [decOp208,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp208 decH208 e
def decZ210 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp209 : MAction := .steps 64
theorem decH209 : decOp209.exec table decZ209 = some decZ210 := by decide +kernel
theorem decR209 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ209.eval e) = some (decZ210.eval e) := by
  simpa only [decOp209,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp209 decH209 e
def decZ211 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp210 : MAction := .steps 27
theorem decH210 : decOp210.exec table decZ210 = some decZ211 := by decide +kernel
theorem decR210 (e : Nat → Nat) : run0 table (clock 0 0 0 0 27 e) (decZ210.eval e) = some (decZ211.eval e) := by
  simpa only [decOp210,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp210 decH210 e
def decZ212 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp211 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH211 : decOp211.exec table decZ211 = some decZ212 := by decide +kernel
theorem decR211 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ211.eval e) = some (decZ212.eval e) := by
  simpa only [decOp211,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp211 decH211 e
def decZ213 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp212 : MAction := .steps 64
theorem decH212 : decOp212.exec table decZ212 = some decZ213 := by decide +kernel
theorem decR212 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ212.eval e) = some (decZ213.eval e) := by
  simpa only [decOp212,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp212 decH212 e
def decZ214 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp213 : MAction := .steps 9
theorem decH213 : decOp213.exec table decZ213 = some decZ214 := by decide +kernel
theorem decR213 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ213.eval e) = some (decZ214.eval e) := by
  simpa only [decOp213,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp213 decH213 e
def decZ215 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp214 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH214 : decOp214.exec table decZ214 = some decZ215 := by decide +kernel
theorem decR214 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ214.eval e) = some (decZ215.eval e) := by
  simpa only [decOp214,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp214 decH214 e
def decZ216 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp215 : MAction := .steps 64
theorem decH215 : decOp215.exec table decZ215 = some decZ216 := by decide +kernel
theorem decR215 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ215.eval e) = some (decZ216.eval e) := by
  simpa only [decOp215,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp215 decH215 e
def decZ217 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp216 : MAction := .steps 64
theorem decH216 : decOp216.exec table decZ216 = some decZ217 := by decide +kernel
theorem decR216 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ216.eval e) = some (decZ217.eval e) := by
  simpa only [decOp216,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp216 decH216 e
def decZ218 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp217 : MAction := .steps 64
theorem decH217 : decOp217.exec table decZ217 = some decZ218 := by decide +kernel
theorem decR217 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ217.eval e) = some (decZ218.eval e) := by
  simpa only [decOp217,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp217 decH217 e
def decZ219 : MZ := ⟨1,(.periodic (b "11101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp218 : MAction := .steps 64
theorem decH218 : decOp218.exec table decZ218 = some decZ219 := by decide +kernel
theorem decR218 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ218.eval e) = some (decZ219.eval e) := by
  simpa only [decOp218,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp218 decH218 e
def decZ220 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp219 : MAction := .steps 3
theorem decH219 : decOp219.exec table decZ219 = some decZ220 := by decide +kernel
theorem decR219 (e : Nat → Nat) : run0 table (clock 0 0 0 0 3 e) (decZ219.eval e) = some (decZ220.eval e) := by
  simpa only [decOp219,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp219 decH219 e
def decZ221 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp220 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH220 : decOp220.exec table decZ220 = some decZ221 := by decide +kernel
theorem decR220 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ220.eval e) = some (decZ221.eval e) := by
  simpa only [decOp220,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp220 decH220 e
def decZ222 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp221 : MAction := .steps 64
theorem decH221 : decOp221.exec table decZ221 = some decZ222 := by decide +kernel
theorem decR221 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ221.eval e) = some (decZ222.eval e) := by
  simpa only [decOp221,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp221 decH221 e
def decZ223 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp222 : MAction := .steps 9
theorem decH222 : decOp222.exec table decZ222 = some decZ223 := by decide +kernel
theorem decR222 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ222.eval e) = some (decZ223.eval e) := by
  simpa only [decOp222,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp222 decH222 e

def decOp223 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH223 : decOp223.exec table decZ223 = some decZ224 := by decide +kernel
theorem decR223 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ223.eval e) = some (decZ224.eval e) := by
  simpa only [decOp223,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp223 decH223 e

theorem decPart208 (e : Nat → Nat) : run0 table (clock 52 0 0 0 560 e) (decZ208.eval e) = some (decZ224.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR208 e) (decR209 e)) (clockJoin (decR210 e) (decR211 e))) (clockJoin (clockJoin (decR212 e) (decR213 e)) (clockJoin (decR214 e) (decR215 e)))) (clockJoin (clockJoin (clockJoin (decR216 e) (decR217 e)) (clockJoin (decR218 e) (decR219 e))) (clockJoin (clockJoin (decR220 e) (decR221 e)) (clockJoin (decR222 e) (decR223 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

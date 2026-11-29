import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ257 : MZ := ⟨0,(.periodic (b "11011110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp256 : MAction := .steps 64
theorem decH256 : decOp256.exec table decZ256 = some decZ257 := by decide +kernel
theorem decR256 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ256.eval e) = some (decZ257.eval e) := by
  simpa only [decOp256,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp256 decH256 e
def decZ258 : MZ := ⟨1,(.periodic (b "111011111110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp257 : MAction := .steps 64
theorem decH257 : decOp257.exec table decZ257 = some decZ258 := by decide +kernel
theorem decR257 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ257.eval e) = some (decZ258.eval e) := by
  simpa only [decOp257,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp257 decH257 e
def decZ259 : MZ := ⟨2,(.periodic (b "0111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp258 : MAction := .steps 64
theorem decH258 : decOp258.exec table decZ258 = some decZ259 := by decide +kernel
theorem decR258 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ258.eval e) = some (decZ259.eval e) := by
  simpa only [decOp258,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp258 decH258 e
def decZ260 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp259 : MAction := .steps 17
theorem decH259 : decOp259.exec table decZ259 = some decZ260 := by decide +kernel
theorem decR259 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (decZ259.eval e) = some (decZ260.eval e) := by
  simpa only [decOp259,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp259 decH259 e
def decZ261 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp260 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH260 : decOp260.exec table decZ260 = some decZ261 := by decide +kernel
theorem decR260 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ260.eval e) = some (decZ261.eval e) := by
  simpa only [decOp260,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp260 decH260 e
def decZ262 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp261 : MAction := .steps 64
theorem decH261 : decOp261.exec table decZ261 = some decZ262 := by decide +kernel
theorem decR261 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ261.eval e) = some (decZ262.eval e) := by
  simpa only [decOp261,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp261 decH261 e

def decOp262 : MAction := .steps 2
theorem decH262 : decOp262.exec table decZ262 = some decZ263 := by decide +kernel
theorem decR262 (e : Nat → Nat) : run0 table (clock 0 0 0 0 2 e) (decZ262.eval e) = some (decZ263.eval e) := by
  simpa only [decOp262,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp262 decH262 e

theorem decPart256 (e : Nat → Nat) : run0 table (clock 9 0 0 0 275 e) (decZ256.eval e) = some (decZ263.eval e) :=
  (clockJoin (clockJoin (decR256 e) (clockJoin (decR257 e) (decR258 e))) (clockJoin (clockJoin (decR259 e) (decR260 e)) (clockJoin (decR261 e) (decR262 e))))

end BB6Coverage.Agent16.Raw44Multi594Packed

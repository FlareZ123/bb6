import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ241 : MZ := ⟨2,(.periodic (b "011010111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp240 : MAction := .steps 64
theorem resetH240 : resetOp240.exec table resetZ240 = some resetZ241 := by decide +kernel
theorem resetR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ240.eval e) = some (resetZ241.eval e) := by
  simpa only [resetOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp240 resetH240 e
def resetZ242 : MZ := ⟨0,(.periodic (b "010111101011110111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp241 : MAction := .steps 64
theorem resetH241 : resetOp241.exec table resetZ241 = some resetZ242 := by decide +kernel
theorem resetR241 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ241.eval e) = some (resetZ242.eval e) := by
  simpa only [resetOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp241 resetH241 e
def resetZ243 : MZ := ⟨3,(.periodic (b "1111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp242 : MAction := .steps 64
theorem resetH242 : resetOp242.exec table resetZ242 = some resetZ243 := by decide +kernel
theorem resetR242 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ242.eval e) = some (resetZ243.eval e) := by
  simpa only [resetOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp242 resetH242 e
def resetZ244 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp243 : MAction := .steps 64
theorem resetH243 : resetOp243.exec table resetZ243 = some resetZ244 := by decide +kernel
theorem resetR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ243.eval e) = some (resetZ244.eval e) := by
  simpa only [resetOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp243 resetH243 e
def resetZ245 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp244 : MAction := .steps 5
theorem resetH244 : resetOp244.exec table resetZ244 = some resetZ245 := by decide +kernel
theorem resetR244 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (resetZ244.eval e) = some (resetZ245.eval e) := by
  simpa only [resetOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp244 resetH244 e
def resetZ246 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp245 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH245 : resetOp245.exec table resetZ245 = some resetZ246 := by decide +kernel
theorem resetR245 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ245.eval e) = some (resetZ246.eval e) := by
  simpa only [resetOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp245 resetH245 e

def resetOp246 : MAction := .steps 59
theorem resetH246 : resetOp246.exec table resetZ246 = some resetZ247 := by decide +kernel
theorem resetR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 59 e) (resetZ246.eval e) = some (resetZ247.eval e) := by
  simpa only [resetOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp246 resetH246 e

theorem resetPart240 (e : Nat → Nat) : run0 table (clock 9 0 0 0 320 e) (resetZ240.eval e) = some (resetZ247.eval e) :=
  (clockJoin (clockJoin (resetR240 e) (clockJoin (resetR241 e) (resetR242 e))) (clockJoin (clockJoin (resetR243 e) (resetR244 e)) (clockJoin (resetR245 e) (resetR246 e))))

end BB6Coverage.Agent16.Raw44Multi647Packed

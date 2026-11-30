import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ225 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp224 : MAction := .steps 17
theorem resetH224 : resetOp224.exec table resetZ224 = some resetZ225 := by decide +kernel
theorem resetR224 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (resetZ224.eval e) = some (resetZ225.eval e) := by
  simpa only [resetOp224,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp224 resetH224 e
def resetZ226 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp225 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH225 : resetOp225.exec table resetZ225 = some resetZ226 := by decide +kernel
theorem resetR225 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ225.eval e) = some (resetZ226.eval e) := by
  simpa only [resetOp225,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp225 resetH225 e
def resetZ227 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp226 : MAction := .steps 61
theorem resetH226 : resetOp226.exec table resetZ226 = some resetZ227 := by decide +kernel
theorem resetR226 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ226.eval e) = some (resetZ227.eval e) := by
  simpa only [resetOp226,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp226 resetH226 e
def resetZ228 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp227 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH227 : resetOp227.exec table resetZ227 = some resetZ228 := by decide +kernel
theorem resetR227 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ227.eval e) = some (resetZ228.eval e) := by
  simpa only [resetOp227,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp227 resetH227 e
def resetZ229 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp228 : MAction := .steps 64
theorem resetH228 : resetOp228.exec table resetZ228 = some resetZ229 := by decide +kernel
theorem resetR228 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ228.eval e) = some (resetZ229.eval e) := by
  simpa only [resetOp228,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp228 resetH228 e
def resetZ230 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp229 : MAction := .steps 64
theorem resetH229 : resetOp229.exec table resetZ229 = some resetZ230 := by decide +kernel
theorem resetR229 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ229.eval e) = some (resetZ230.eval e) := by
  simpa only [resetOp229,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp229 resetH229 e
def resetZ231 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp230 : MAction := .steps 64
theorem resetH230 : resetOp230.exec table resetZ230 = some resetZ231 := by decide +kernel
theorem resetR230 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ230.eval e) = some (resetZ231.eval e) := by
  simpa only [resetOp230,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp230 resetH230 e
def resetZ232 : MZ := ⟨2,(.periodic (b "01111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp231 : MAction := .steps 64
theorem resetH231 : resetOp231.exec table resetZ231 = some resetZ232 := by decide +kernel
theorem resetR231 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ231.eval e) = some (resetZ232.eval e) := by
  simpa only [resetOp231,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp231 resetH231 e
def resetZ233 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp232 : MAction := .steps 64
theorem resetH232 : resetOp232.exec table resetZ232 = some resetZ233 := by decide +kernel
theorem resetR232 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ232.eval e) = some (resetZ233.eval e) := by
  simpa only [resetOp232,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp232 resetH232 e
def resetZ234 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp233 : MAction := .steps 5
theorem resetH233 : resetOp233.exec table resetZ233 = some resetZ234 := by decide +kernel
theorem resetR233 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (resetZ233.eval e) = some (resetZ234.eval e) := by
  simpa only [resetOp233,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp233 resetH233 e
def resetZ235 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp234 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH234 : resetOp234.exec table resetZ234 = some resetZ235 := by decide +kernel
theorem resetR234 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ234.eval e) = some (resetZ235.eval e) := by
  simpa only [resetOp234,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp234 resetH234 e
def resetZ236 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp235 : MAction := .steps 61
theorem resetH235 : resetOp235.exec table resetZ235 = some resetZ236 := by decide +kernel
theorem resetR235 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ235.eval e) = some (resetZ236.eval e) := by
  simpa only [resetOp235,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp235 resetH235 e
def resetZ237 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp236 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH236 : resetOp236.exec table resetZ236 = some resetZ237 := by decide +kernel
theorem resetR236 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ236.eval e) = some (resetZ237.eval e) := by
  simpa only [resetOp236,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp236 resetH236 e
def resetZ238 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp237 : MAction := .steps 64
theorem resetH237 : resetOp237.exec table resetZ237 = some resetZ238 := by decide +kernel
theorem resetR237 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ237.eval e) = some (resetZ238.eval e) := by
  simpa only [resetOp237,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp237 resetH237 e
def resetZ239 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp238 : MAction := .steps 64
theorem resetH238 : resetOp238.exec table resetZ238 = some resetZ239 := by decide +kernel
theorem resetR238 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ238.eval e) = some (resetZ239.eval e) := by
  simpa only [resetOp238,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp238 resetH238 e

def resetOp239 : MAction := .steps 64
theorem resetH239 : resetOp239.exec table resetZ239 = some resetZ240 := by decide +kernel
theorem resetR239 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ239.eval e) = some (resetZ240.eval e) := by
  simpa only [resetOp239,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp239 resetH239 e

theorem resetPart224 (e : Nat → Nat) : run0 table (clock 56 0 0 0 656 e) (resetZ224.eval e) = some (resetZ240.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR224 e) (resetR225 e)) (clockJoin (resetR226 e) (resetR227 e))) (clockJoin (clockJoin (resetR228 e) (resetR229 e)) (clockJoin (resetR230 e) (resetR231 e)))) (clockJoin (clockJoin (clockJoin (resetR232 e) (resetR233 e)) (clockJoin (resetR234 e) (resetR235 e))) (clockJoin (clockJoin (resetR236 e) (resetR237 e)) (clockJoin (resetR238 e) (resetR239 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

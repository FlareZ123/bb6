import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ193 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp192 : MAction := .steps 64
theorem resetH192 : resetOp192.exec table resetZ192 = some resetZ193 := by decide +kernel
theorem resetR192 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ192.eval e) = some (resetZ193.eval e) := by
  simpa only [resetOp192,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp192 resetH192 e
def resetZ194 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp193 : MAction := .steps 64
theorem resetH193 : resetOp193.exec table resetZ193 = some resetZ194 := by decide +kernel
theorem resetR193 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ193.eval e) = some (resetZ194.eval e) := by
  simpa only [resetOp193,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp193 resetH193 e
def resetZ195 : MZ := ⟨3,(.periodic (b "0011111011111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp194 : MAction := .steps 64
theorem resetH194 : resetOp194.exec table resetZ194 = some resetZ195 := by decide +kernel
theorem resetR194 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ194.eval e) = some (resetZ195.eval e) := by
  simpa only [resetOp194,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp194 resetH194 e
def resetZ196 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp195 : MAction := .steps 64
theorem resetH195 : resetOp195.exec table resetZ195 = some resetZ196 := by decide +kernel
theorem resetR195 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ195.eval e) = some (resetZ196.eval e) := by
  simpa only [resetOp195,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp195 resetH195 e
def resetZ197 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp196 : MAction := .steps 5
theorem resetH196 : resetOp196.exec table resetZ196 = some resetZ197 := by decide +kernel
theorem resetR196 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (resetZ196.eval e) = some (resetZ197.eval e) := by
  simpa only [resetOp196,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp196 resetH196 e
def resetZ198 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp197 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH197 : resetOp197.exec table resetZ197 = some resetZ198 := by decide +kernel
theorem resetR197 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ197.eval e) = some (resetZ198.eval e) := by
  simpa only [resetOp197,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp197 resetH197 e
def resetZ199 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp198 : MAction := .steps 61
theorem resetH198 : resetOp198.exec table resetZ198 = some resetZ199 := by decide +kernel
theorem resetR198 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ198.eval e) = some (resetZ199.eval e) := by
  simpa only [resetOp198,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp198 resetH198 e
def resetZ200 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp199 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH199 : resetOp199.exec table resetZ199 = some resetZ200 := by decide +kernel
theorem resetR199 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ199.eval e) = some (resetZ200.eval e) := by
  simpa only [resetOp199,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp199 resetH199 e
def resetZ201 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp200 : MAction := .steps 64
theorem resetH200 : resetOp200.exec table resetZ200 = some resetZ201 := by decide +kernel
theorem resetR200 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ200.eval e) = some (resetZ201.eval e) := by
  simpa only [resetOp200,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp200 resetH200 e
def resetZ202 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp201 : MAction := .steps 64
theorem resetH201 : resetOp201.exec table resetZ201 = some resetZ202 := by decide +kernel
theorem resetR201 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ201.eval e) = some (resetZ202.eval e) := by
  simpa only [resetOp201,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp201 resetH201 e
def resetZ203 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp202 : MAction := .steps 64
theorem resetH202 : resetOp202.exec table resetZ202 = some resetZ203 := by decide +kernel
theorem resetR202 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ202.eval e) = some (resetZ203.eval e) := by
  simpa only [resetOp202,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp202 resetH202 e
def resetZ204 : MZ := ⟨3,(.periodic (b "001111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp203 : MAction := .steps 64
theorem resetH203 : resetOp203.exec table resetZ203 = some resetZ204 := by decide +kernel
theorem resetR203 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ203.eval e) = some (resetZ204.eval e) := by
  simpa only [resetOp203,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp203 resetH203 e
def resetZ205 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp204 : MAction := .steps 41
theorem resetH204 : resetOp204.exec table resetZ204 = some resetZ205 := by decide +kernel
theorem resetR204 (e : Nat → Nat) : run0 table (clock 0 0 0 0 41 e) (resetZ204.eval e) = some (resetZ205.eval e) := by
  simpa only [resetOp204,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp204 resetH204 e
def resetZ206 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp205 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH205 : resetOp205.exec table resetZ205 = some resetZ206 := by decide +kernel
theorem resetR205 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ205.eval e) = some (resetZ206.eval e) := by
  simpa only [resetOp205,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp205 resetH205 e
def resetZ207 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp206 : MAction := .steps 61
theorem resetH206 : resetOp206.exec table resetZ206 = some resetZ207 := by decide +kernel
theorem resetR206 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ206.eval e) = some (resetZ207.eval e) := by
  simpa only [resetOp206,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp206 resetH206 e

def resetOp207 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH207 : resetOp207.exec table resetZ207 = some resetZ208 := by decide +kernel
theorem resetR207 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ207.eval e) = some (resetZ208.eval e) := by
  simpa only [resetOp207,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp207 resetH207 e

theorem resetPart192 (e : Nat → Nat) : run0 table (clock 56 0 0 0 680 e) (resetZ192.eval e) = some (resetZ208.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR192 e) (resetR193 e)) (clockJoin (resetR194 e) (resetR195 e))) (clockJoin (clockJoin (resetR196 e) (resetR197 e)) (clockJoin (resetR198 e) (resetR199 e)))) (clockJoin (clockJoin (clockJoin (resetR200 e) (resetR201 e)) (clockJoin (resetR202 e) (resetR203 e))) (clockJoin (clockJoin (resetR204 e) (resetR205 e)) (clockJoin (resetR206 e) (resetR207 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

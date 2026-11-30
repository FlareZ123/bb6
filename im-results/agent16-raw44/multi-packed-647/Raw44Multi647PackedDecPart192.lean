import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ193 : MZ := ⟨2,(.periodic (b "0111110111101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1110011100111010011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp192 : MAction := .steps 64
theorem decH192 : decOp192.exec table decZ192 = some decZ193 := by decide +kernel
theorem decR192 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ192.eval e) = some (decZ193.eval e) := by
  simpa only [decOp192,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp192 decH192 e
def decZ194 : MZ := ⟨1,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp193 : MAction := .steps 64
theorem decH193 : decOp193.exec table decZ193 = some decZ194 := by decide +kernel
theorem decR193 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ193.eval e) = some (decZ194.eval e) := by
  simpa only [decOp193,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp193 decH193 e
def decZ195 : MZ := ⟨1,(.periodic (b "111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp194 : MAction := .steps 64
theorem decH194 : decOp194.exec table decZ194 = some decZ195 := by decide +kernel
theorem decR194 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ194.eval e) = some (decZ195.eval e) := by
  simpa only [decOp194,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp194 decH194 e
def decZ196 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp195 : MAction := .steps 1
theorem decH195 : decOp195.exec table decZ195 = some decZ196 := by decide +kernel
theorem decR195 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ195.eval e) = some (decZ196.eval e) := by
  simpa only [decOp195,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp195 decH195 e
def decZ197 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp196 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH196 : decOp196.exec table decZ196 = some decZ197 := by decide +kernel
theorem decR196 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ196.eval e) = some (decZ197.eval e) := by
  simpa only [decOp196,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp196 decH196 e
def decZ198 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp197 : MAction := .steps 61
theorem decH197 : decOp197.exec table decZ197 = some decZ198 := by decide +kernel
theorem decR197 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ197.eval e) = some (decZ198.eval e) := by
  simpa only [decOp197,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp197 decH197 e
def decZ199 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp198 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH198 : decOp198.exec table decZ198 = some decZ199 := by decide +kernel
theorem decR198 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ198.eval e) = some (decZ199.eval e) := by
  simpa only [decOp198,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp198 decH198 e
def decZ200 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp199 : MAction := .steps 64
theorem decH199 : decOp199.exec table decZ199 = some decZ200 := by decide +kernel
theorem decR199 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ199.eval e) = some (decZ200.eval e) := by
  simpa only [decOp199,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp199 decH199 e
def decZ201 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp200 : MAction := .steps 64
theorem decH200 : decOp200.exec table decZ200 = some decZ201 := by decide +kernel
theorem decR200 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ200.eval e) = some (decZ201.eval e) := by
  simpa only [decOp200,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp200 decH200 e
def decZ202 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp201 : MAction := .steps 64
theorem decH201 : decOp201.exec table decZ201 = some decZ202 := by decide +kernel
theorem decR201 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ201.eval e) = some (decZ202.eval e) := by
  simpa only [decOp201,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp201 decH201 e
def decZ203 : MZ := ⟨3,(.periodic (b "0011111011111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp202 : MAction := .steps 64
theorem decH202 : decOp202.exec table decZ202 = some decZ203 := by decide +kernel
theorem decR202 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ202.eval e) = some (decZ203.eval e) := by
  simpa only [decOp202,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp202 decH202 e
def decZ204 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp203 : MAction := .steps 64
theorem decH203 : decOp203.exec table decZ203 = some decZ204 := by decide +kernel
theorem decR203 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ203.eval e) = some (decZ204.eval e) := by
  simpa only [decOp203,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp203 decH203 e
def decZ205 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp204 : MAction := .steps 5
theorem decH204 : decOp204.exec table decZ204 = some decZ205 := by decide +kernel
theorem decR204 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (decZ204.eval e) = some (decZ205.eval e) := by
  simpa only [decOp204,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp204 decH204 e
def decZ206 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp205 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH205 : decOp205.exec table decZ205 = some decZ206 := by decide +kernel
theorem decR205 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ205.eval e) = some (decZ206.eval e) := by
  simpa only [decOp205,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp205 decH205 e
def decZ207 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp206 : MAction := .steps 61
theorem decH206 : decOp206.exec table decZ206 = some decZ207 := by decide +kernel
theorem decR206 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ206.eval e) = some (decZ207.eval e) := by
  simpa only [decOp206,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp206 decH206 e

def decOp207 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100011100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH207 : decOp207.exec table decZ207 = some decZ208 := by decide +kernel
theorem decR207 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ207.eval e) = some (decZ208.eval e) := by
  simpa only [decOp207,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp207 decH207 e

theorem decPart192 (e : Nat → Nat) : run0 table (clock 56 0 0 0 640 e) (decZ192.eval e) = some (decZ208.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR192 e) (decR193 e)) (clockJoin (decR194 e) (decR195 e))) (clockJoin (clockJoin (decR196 e) (decR197 e)) (clockJoin (decR198 e) (decR199 e)))) (clockJoin (clockJoin (clockJoin (decR200 e) (decR201 e)) (clockJoin (decR202 e) (decR203 e))) (clockJoin (clockJoin (decR204 e) (decR205 e)) (clockJoin (decR206 e) (decR207 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ225 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp224 : MAction := .steps 64
theorem decH224 : decOp224.exec table decZ224 = some decZ225 := by decide +kernel
theorem decR224 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ224.eval e) = some (decZ225.eval e) := by
  simpa only [decOp224,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp224 decH224 e
def decZ226 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100111001110011101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp225 : MAction := .steps 64
theorem decH225 : decOp225.exec table decZ225 = some decZ226 := by decide +kernel
theorem decR225 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ225.eval e) = some (decZ226.eval e) := by
  simpa only [decOp225,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp225 decH225 e
def decZ227 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111101100111001111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp226 : MAction := .steps 64
theorem decH226 : decOp226.exec table decZ226 = some decZ227 := by decide +kernel
theorem decR226 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ226.eval e) = some (decZ227.eval e) := by
  simpa only [decOp226,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp226 decH226 e
def decZ228 : MZ := ⟨0,(.periodic (b "11011110111101111111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110111001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp227 : MAction := .steps 64
theorem decH227 : decOp227.exec table decZ227 = some decZ228 := by decide +kernel
theorem decR227 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ227.eval e) = some (decZ228.eval e) := by
  simpa only [decOp227,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp227 decH227 e
def decZ229 : MZ := ⟨1,(.periodic (b "111011111110111101111111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp228 : MAction := .steps 64
theorem decH228 : decOp228.exec table decZ228 = some decZ229 := by decide +kernel
theorem decR228 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ228.eval e) = some (decZ229.eval e) := by
  simpa only [decOp228,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp228 decH228 e
def decZ230 : MZ := ⟨2,(.periodic (b "0111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp229 : MAction := .steps 64
theorem decH229 : decOp229.exec table decZ229 = some decZ230 := by decide +kernel
theorem decR229 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ229.eval e) = some (decZ230.eval e) := by
  simpa only [decOp229,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp229 decH229 e
def decZ231 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp230 : MAction := .steps 17
theorem decH230 : decOp230.exec table decZ230 = some decZ231 := by decide +kernel
theorem decR230 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (decZ230.eval e) = some (decZ231.eval e) := by
  simpa only [decOp230,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp230 decH230 e
def decZ232 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp231 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH231 : decOp231.exec table decZ231 = some decZ232 := by decide +kernel
theorem decR231 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ231.eval e) = some (decZ232.eval e) := by
  simpa only [decOp231,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp231 decH231 e
def decZ233 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp232 : MAction := .steps 64
theorem decH232 : decOp232.exec table decZ232 = some decZ233 := by decide +kernel
theorem decR232 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ232.eval e) = some (decZ233.eval e) := by
  simpa only [decOp232,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp232 decH232 e
def decZ234 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp233 : MAction := .steps 9
theorem decH233 : decOp233.exec table decZ233 = some decZ234 := by decide +kernel
theorem decR233 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ233.eval e) = some (decZ234.eval e) := by
  simpa only [decOp233,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp233 decH233 e
def decZ235 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100111001110011100111001110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp234 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH234 : decOp234.exec table decZ234 = some decZ235 := by decide +kernel
theorem decR234 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ234.eval e) = some (decZ235.eval e) := by
  simpa only [decOp234,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp234 decH234 e
def decZ236 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11100111001110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp235 : MAction := .steps 64
theorem decH235 : decOp235.exec table decZ235 = some decZ236 := by decide +kernel
theorem decR235 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ235.eval e) = some (decZ236.eval e) := by
  simpa only [decOp235,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp235 decH235 e
def decZ237 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp236 : MAction := .steps 64
theorem decH236 : decOp236.exec table decZ236 = some decZ237 := by decide +kernel
theorem decR236 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ236.eval e) = some (decZ237.eval e) := by
  simpa only [decOp236,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp236 decH236 e
def decZ238 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "110001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp237 : MAction := .steps 64
theorem decH237 : decOp237.exec table decZ237 = some decZ238 := by decide +kernel
theorem decR237 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ237.eval e) = some (decZ238.eval e) := by
  simpa only [decOp237,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp237 decH237 e
def decZ239 : MZ := ⟨1,(.periodic (b "1110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp238 : MAction := .steps 64
theorem decH238 : decOp238.exec table decZ238 = some decZ239 := by decide +kernel
theorem decR238 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ238.eval e) = some (decZ239.eval e) := by
  simpa only [decOp238,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp238 decH238 e

def decOp239 : MAction := .steps 39
theorem decH239 : decOp239.exec table decZ239 = some decZ240 := by decide +kernel
theorem decR239 (e : Nat → Nat) : run0 table (clock 0 0 0 0 39 e) (decZ239.eval e) = some (decZ240.eval e) := by
  simpa only [decOp239,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp239 decH239 e

theorem decPart224 (e : Nat → Nat) : run0 table (clock 26 0 0 0 769 e) (decZ224.eval e) = some (decZ240.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR224 e) (decR225 e)) (clockJoin (decR226 e) (decR227 e))) (clockJoin (clockJoin (decR228 e) (decR229 e)) (clockJoin (decR230 e) (decR231 e)))) (clockJoin (clockJoin (clockJoin (decR232 e) (decR233 e)) (clockJoin (decR234 e) (decR235 e))) (clockJoin (clockJoin (decR236 e) (decR237 e)) (clockJoin (decR238 e) (decR239 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

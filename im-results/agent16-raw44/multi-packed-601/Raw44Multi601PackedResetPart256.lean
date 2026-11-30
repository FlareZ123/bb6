import Raw44Multi601PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ257 : MZ := ⟨1,(.periodic (b "110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp256 : MAction := .steps 64
theorem resetH256 : resetOp256.exec table resetZ256 = some resetZ257 := by decide +kernel
theorem resetR256 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ256.eval e) = some (resetZ257.eval e) := by
  simpa only [resetOp256,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp256 resetH256 e
def resetZ258 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp257 : MAction := .steps 25
theorem resetH257 : resetOp257.exec table resetZ257 = some resetZ258 := by decide +kernel
theorem resetR257 (e : Nat → Nat) : run0 table (clock 0 0 0 0 25 e) (resetZ257.eval e) = some (resetZ258.eval e) := by
  simpa only [resetOp257,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp257 resetH257 e
def resetZ259 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp258 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH258 : resetOp258.exec table resetZ258 = some resetZ259 := by decide +kernel
theorem resetR258 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ258.eval e) = some (resetZ259.eval e) := by
  simpa only [resetOp258,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp258 resetH258 e
def resetZ260 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp259 : MAction := .steps 64
theorem resetH259 : resetOp259.exec table resetZ259 = some resetZ260 := by decide +kernel
theorem resetR259 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ259.eval e) = some (resetZ260.eval e) := by
  simpa only [resetOp259,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp259 resetH259 e
def resetZ261 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp260 : MAction := .steps 1
theorem resetH260 : resetOp260.exec table resetZ260 = some resetZ261 := by decide +kernel
theorem resetR260 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ260.eval e) = some (resetZ261.eval e) := by
  simpa only [resetOp260,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp260 resetH260 e
def resetZ262 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp261 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 21
theorem resetH261 : resetOp261.exec table resetZ261 = some resetZ262 := by decide +kernel
theorem resetR261 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ261.eval e) = some (resetZ262.eval e) := by
  simpa only [resetOp261,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp261 resetH261 e
def resetZ263 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp262 : MAction := .steps 64
theorem resetH262 : resetOp262.exec table resetZ262 = some resetZ263 := by decide +kernel
theorem resetR262 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ262.eval e) = some (resetZ263.eval e) := by
  simpa only [resetOp262,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp262 resetH262 e
def resetZ264 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp263 : MAction := .steps 64
theorem resetH263 : resetOp263.exec table resetZ263 = some resetZ264 := by decide +kernel
theorem resetR263 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ263.eval e) = some (resetZ264.eval e) := by
  simpa only [resetOp263,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp263 resetH263 e
def resetZ265 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp264 : MAction := .steps 64
theorem resetH264 : resetOp264.exec table resetZ264 = some resetZ265 := by decide +kernel
theorem resetR264 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ264.eval e) = some (resetZ265.eval e) := by
  simpa only [resetOp264,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp264 resetH264 e
def resetZ266 : MZ := ⟨0,(.periodic (b "1101011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp265 : MAction := .steps 64
theorem resetH265 : resetOp265.exec table resetZ265 = some resetZ266 := by decide +kernel
theorem resetR265 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ265.eval e) = some (resetZ266.eval e) := by
  simpa only [resetOp265,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp265 resetH265 e
def resetZ267 : MZ := ⟨2,(.periodic (b "1010111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp266 : MAction := .steps 64
theorem resetH266 : resetOp266.exec table resetZ266 = some resetZ267 := by decide +kernel
theorem resetR266 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ266.eval e) = some (resetZ267.eval e) := by
  simpa only [resetOp266,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp266 resetH266 e
def resetZ268 : MZ := ⟨1,(.periodic (b "11110111111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp267 : MAction := .steps 64
theorem resetH267 : resetOp267.exec table resetZ267 = some resetZ268 := by decide +kernel
theorem resetR267 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ267.eval e) = some (resetZ268.eval e) := by
  simpa only [resetOp267,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp267 resetH267 e
def resetZ269 : MZ := ⟨1,(.periodic (b "0111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp268 : MAction := .steps 64
theorem resetH268 : resetOp268.exec table resetZ268 = some resetZ269 := by decide +kernel
theorem resetR268 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ268.eval e) = some (resetZ269.eval e) := by
  simpa only [resetOp268,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp268 resetH268 e
def resetZ270 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp269 : MAction := .steps 23
theorem resetH269 : resetOp269.exec table resetZ269 = some resetZ270 := by decide +kernel
theorem resetR269 (e : Nat → Nat) : run0 table (clock 0 0 0 0 23 e) (resetZ269.eval e) = some (resetZ270.eval e) := by
  simpa only [resetOp269,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp269 resetH269 e
def resetZ271 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp270 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH270 : resetOp270.exec table resetZ270 = some resetZ271 := by decide +kernel
theorem resetR270 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ270.eval e) = some (resetZ271.eval e) := by
  simpa only [resetOp270,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp270 resetH270 e

def resetOp271 : MAction := .steps 61
theorem resetH271 : resetOp271.exec table resetZ271 = some resetZ272 := by decide +kernel
theorem resetR271 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ271.eval e) = some (resetZ272.eval e) := by
  simpa only [resetOp271,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp271 resetH271 e

theorem resetPart256 (e : Nat → Nat) : run0 table (clock 39 0 0 0 686 e) (resetZ256.eval e) = some (resetZ272.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR256 e) (resetR257 e)) (clockJoin (resetR258 e) (resetR259 e))) (clockJoin (clockJoin (resetR260 e) (resetR261 e)) (clockJoin (resetR262 e) (resetR263 e)))) (clockJoin (clockJoin (clockJoin (resetR264 e) (resetR265 e)) (clockJoin (resetR266 e) (resetR267 e))) (clockJoin (clockJoin (resetR268 e) (resetR269 e)) (clockJoin (resetR270 e) (resetR271 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

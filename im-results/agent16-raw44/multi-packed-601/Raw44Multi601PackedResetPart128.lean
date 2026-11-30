import Raw44Multi601PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ129 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp128 : MAction := .steps 1
theorem resetH128 : resetOp128.exec table resetZ128 = some resetZ129 := by decide +kernel
theorem resetR128 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ128.eval e) = some (resetZ129.eval e) := by
  simpa only [resetOp128,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp128 resetH128 e
def resetZ130 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp129 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem resetH129 : resetOp129.exec table resetZ129 = some resetZ130 := by decide +kernel
theorem resetR129 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ129.eval e) = some (resetZ130.eval e) := by
  simpa only [resetOp129,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp129 resetH129 e
def resetZ131 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp130 : MAction := .steps 64
theorem resetH130 : resetOp130.exec table resetZ130 = some resetZ131 := by decide +kernel
theorem resetR130 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ130.eval e) = some (resetZ131.eval e) := by
  simpa only [resetOp130,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp130 resetH130 e
def resetZ132 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp131 : MAction := .steps 64
theorem resetH131 : resetOp131.exec table resetZ131 = some resetZ132 := by decide +kernel
theorem resetR131 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ131.eval e) = some (resetZ132.eval e) := by
  simpa only [resetOp131,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp131 resetH131 e
def resetZ133 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp132 : MAction := .steps 64
theorem resetH132 : resetOp132.exec table resetZ132 = some resetZ133 := by decide +kernel
theorem resetR132 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ132.eval e) = some (resetZ133.eval e) := by
  simpa only [resetOp132,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp132 resetH132 e
def resetZ134 : MZ := ⟨2,(.periodic (b "0111011111110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp133 : MAction := .steps 64
theorem resetH133 : resetOp133.exec table resetZ133 = some resetZ134 := by decide +kernel
theorem resetR133 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ133.eval e) = some (resetZ134.eval e) := by
  simpa only [resetOp133,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp133 resetH133 e
def resetZ135 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp134 : MAction := .steps 41
theorem resetH134 : resetOp134.exec table resetZ134 = some resetZ135 := by decide +kernel
theorem resetR134 (e : Nat → Nat) : run0 table (clock 0 0 0 0 41 e) (resetZ134.eval e) = some (resetZ135.eval e) := by
  simpa only [resetOp134,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp134 resetH134 e
def resetZ136 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp135 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH135 : resetOp135.exec table resetZ135 = some resetZ136 := by decide +kernel
theorem resetR135 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ135.eval e) = some (resetZ136.eval e) := by
  simpa only [resetOp135,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp135 resetH135 e
def resetZ137 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp136 : MAction := .steps 64
theorem resetH136 : resetOp136.exec table resetZ136 = some resetZ137 := by decide +kernel
theorem resetR136 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ136.eval e) = some (resetZ137.eval e) := by
  simpa only [resetOp136,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp136 resetH136 e
def resetZ138 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp137 : MAction := .steps 1
theorem resetH137 : resetOp137.exec table resetZ137 = some resetZ138 := by decide +kernel
theorem resetR137 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ137.eval e) = some (resetZ138.eval e) := by
  simpa only [resetOp137,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp137 resetH137 e
def resetZ139 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp138 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem resetH138 : resetOp138.exec table resetZ138 = some resetZ139 := by decide +kernel
theorem resetR138 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ138.eval e) = some (resetZ139.eval e) := by
  simpa only [resetOp138,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp138 resetH138 e
def resetZ140 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp139 : MAction := .steps 64
theorem resetH139 : resetOp139.exec table resetZ139 = some resetZ140 := by decide +kernel
theorem resetR139 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ139.eval e) = some (resetZ140.eval e) := by
  simpa only [resetOp139,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp139 resetH139 e
def resetZ141 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp140 : MAction := .steps 64
theorem resetH140 : resetOp140.exec table resetZ140 = some resetZ141 := by decide +kernel
theorem resetR140 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ140.eval e) = some (resetZ141.eval e) := by
  simpa only [resetOp140,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp140 resetH140 e
def resetZ142 : MZ := ⟨3,(.periodic (b "10111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp141 : MAction := .steps 64
theorem resetH141 : resetOp141.exec table resetZ141 = some resetZ142 := by decide +kernel
theorem resetR141 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ141.eval e) = some (resetZ142.eval e) := by
  simpa only [resetOp141,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp141 resetH141 e
def resetZ143 : MZ := ⟨2,(.periodic (b "1111101111101111011111111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp142 : MAction := .steps 64
theorem resetH142 : resetOp142.exec table resetZ142 = some resetZ143 := by decide +kernel
theorem resetR142 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ142.eval e) = some (resetZ143.eval e) := by
  simpa only [resetOp142,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp142 resetH142 e

def resetOp143 : MAction := .steps 12
theorem resetH143 : resetOp143.exec table resetZ143 = some resetZ144 := by decide +kernel
theorem resetR143 (e : Nat → Nat) : run0 table (clock 0 0 0 0 12 e) (resetZ143.eval e) = some (resetZ144.eval e) := by
  simpa only [resetOp143,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp143 resetH143 e

theorem resetPart128 (e : Nat → Nat) : run0 table (clock 51 0 0 0 631 e) (resetZ128.eval e) = some (resetZ144.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR128 e) (resetR129 e)) (clockJoin (resetR130 e) (resetR131 e))) (clockJoin (clockJoin (resetR132 e) (resetR133 e)) (clockJoin (resetR134 e) (resetR135 e)))) (clockJoin (clockJoin (clockJoin (resetR136 e) (resetR137 e)) (clockJoin (resetR138 e) (resetR139 e))) (clockJoin (clockJoin (resetR140 e) (resetR141 e)) (clockJoin (resetR142 e) (resetR143 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

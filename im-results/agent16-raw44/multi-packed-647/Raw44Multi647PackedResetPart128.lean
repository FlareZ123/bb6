import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ129 : MZ := ⟨1,(.periodic (b "0110101111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp128 : MAction := .steps 64
theorem resetH128 : resetOp128.exec table resetZ128 = some resetZ129 := by decide +kernel
theorem resetR128 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ128.eval e) = some (resetZ129.eval e) := by
  simpa only [resetOp128,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp128 resetH128 e
def resetZ130 : MZ := ⟨3,(.periodic (b "101110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp129 : MAction := .steps 64
theorem resetH129 : resetOp129.exec table resetZ129 = some resetZ130 := by decide +kernel
theorem resetR129 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ129.eval e) = some (resetZ130.eval e) := by
  simpa only [resetOp129,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp129 resetH129 e
def resetZ131 : MZ := ⟨1,(.periodic (b "0110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp130 : MAction := .steps 8
theorem resetH130 : resetOp130.exec table resetZ130 = some resetZ131 := by decide +kernel
theorem resetR130 (e : Nat → Nat) : run0 table (clock 0 0 0 0 8 e) (resetZ130.eval e) = some (resetZ131.eval e) := by
  simpa only [resetOp130,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp130 resetH130 e
def resetZ132 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "1110001110001111110011100111") (b "00111") 3 (.lit (b "111")))⟩

def resetOp131 : MAction := .right (b "0") (b "111000111000111") (b "000111") (b "111011") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem resetH131 : resetOp131.exec table resetZ131 = some resetZ132 := by decide +kernel
theorem resetR131 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (resetZ131.eval e) = some (resetZ132.eval e) := by
  simpa only [resetOp131,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp131 resetH131 e
def resetZ133 : MZ := ⟨1,(.periodic (b "011011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "01111110011100111") (b "00111") 3 (.lit (b "111")))⟩

def resetOp132 : MAction := .steps 17
theorem resetH132 : resetOp132.exec table resetZ132 = some resetZ133 := by decide +kernel
theorem resetR132 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (resetZ132.eval e) = some (resetZ133.eval e) := by
  simpa only [resetOp132,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp132 resetH132 e
def resetZ134 : MZ := ⟨1,(.periodic (b "0") (b "10111") 3 (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "01111110011100111111"))⟩

def resetOp133 : MAction := .right (b "0") (b "01111110011100111") (b "00111") (b "10111") (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "111")) 3 19
theorem resetH133 : resetOp133.exec table resetZ133 = some resetZ134 := by decide +kernel
theorem resetR133 (e : Nat → Nat) : run0 table (clock 0 0 0 19 0 e) (resetZ133.eval e) = some (resetZ134.eval e) := by
  simpa only [resetOp133,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp133 resetH133 e
def resetZ135 : MZ := ⟨3,(.periodic (b "011010101111011110111") (b "10111") 3 (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "1111"))⟩

def resetOp134 : MAction := .steps 64
theorem resetH134 : resetOp134.exec table resetZ134 = some resetZ135 := by decide +kernel
theorem resetR134 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ134.eval e) = some (resetZ135.eval e) := by
  simpa only [resetOp134,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp134 resetH134 e
def resetZ136 : MZ := ⟨2,(.periodic (b "011111011110111") (b "10111") 3 (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "1110011100111111"))⟩

def resetOp135 : MAction := .steps 64
theorem resetH135 : resetOp135.exec table resetZ135 = some resetZ136 := by decide +kernel
theorem resetR135 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ135.eval e) = some (resetZ136.eval e) := by
  simpa only [resetOp135,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp135 resetH135 e
def resetZ137 : MZ := ⟨1,(.periodic (b "1110111101111111011110111") (b "10111") 3 (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "011100111111"))⟩

def resetOp136 : MAction := .steps 64
theorem resetH136 : resetOp136.exec table resetZ136 = some resetZ137 := by decide +kernel
theorem resetR136 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ136.eval e) = some (resetZ137.eval e) := by
  simpa only [resetOp136,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp136 resetH136 e
def resetZ138 : MZ := ⟨1,(.periodic (b "1111011110111") (b "10111") 3 (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "000111001110011100111111"))⟩

def resetOp137 : MAction := .steps 20
theorem resetH137 : resetOp137.exec table resetZ137 = some resetZ138 := by decide +kernel
theorem resetR137 (e : Nat → Nat) : run0 table (clock 0 0 0 0 20 e) (resetZ137.eval e) = some (resetZ138.eval e) := by
  simpa only [resetOp137,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp137 resetH137 e
def resetZ139 : MZ := ⟨1,(.periodic (b "111101111011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "") (b "11100") 3 (.lit (b "000111001110011100111111")))⟩

def resetOp138 : MAction := .left (b "1111011110111") (b "") (b "10111") (b "11100") (.periodic (b "11011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "000111001110011100111111")) 3 9
theorem resetH138 : resetOp138.exec table resetZ138 = some resetZ139 := by decide +kernel
theorem resetR138 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (resetZ138.eval e) = some (resetZ139.eval e) := by
  simpa only [resetOp138,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp138 resetH138 e
def resetZ140 : MZ := ⟨1,(.periodic (b "1111011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))⟩

def resetOp139 : MAction := .steps 9
theorem resetH139 : resetOp139.exec table resetZ139 = some resetZ140 := by decide +kernel
theorem resetR139 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ139.eval e) = some (resetZ140.eval e) := by
  simpa only [resetOp139,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp139 resetH139 e
def resetZ141 : MZ := ⟨1,(.periodic (b "1111011111011111011110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp140 : MAction := .left (b "1111011111011111011") (b "") (b "111011") (b "011100") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))) 1 10
theorem resetH140 : resetOp140.exec table resetZ140 = some resetZ141 := by decide +kernel
theorem resetR140 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (resetZ140.eval e) = some (resetZ141.eval e) := by
  simpa only [resetOp140,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp140 resetH140 e
def resetZ142 : MZ := ⟨2,(.periodic (b "01111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp141 : MAction := .steps 64
theorem resetH141 : resetOp141.exec table resetZ141 = some resetZ142 := by decide +kernel
theorem resetR141 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ141.eval e) = some (resetZ142.eval e) := by
  simpa only [resetOp141,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp141 resetH141 e
def resetZ143 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp142 : MAction := .steps 55
theorem resetH142 : resetOp142.exec table resetZ142 = some resetZ143 := by decide +kernel
theorem resetR142 (e : Nat → Nat) : run0 table (clock 0 0 0 0 55 e) (resetZ142.eval e) = some (resetZ143.eval e) := by
  simpa only [resetOp142,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp142 resetH142 e

def resetOp143 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH143 : resetOp143.exec table resetZ143 = some resetZ144 := by decide +kernel
theorem resetR143 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ143.eval e) = some (resetZ144.eval e) := by
  simpa only [resetOp143,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp143 resetH143 e

theorem resetPart128 (e : Nat → Nat) : run0 table (clock 9 20 0 28 493 e) (resetZ128.eval e) = some (resetZ144.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR128 e) (resetR129 e)) (clockJoin (resetR130 e) (resetR131 e))) (clockJoin (clockJoin (resetR132 e) (resetR133 e)) (clockJoin (resetR134 e) (resetR135 e)))) (clockJoin (clockJoin (clockJoin (resetR136 e) (resetR137 e)) (clockJoin (resetR138 e) (resetR139 e))) (clockJoin (clockJoin (resetR140 e) (resetR141 e)) (clockJoin (resetR142 e) (resetR143 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ129 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp128 : MAction := .steps 61
theorem decH128 : decOp128.exec table decZ128 = some decZ129 := by decide +kernel
theorem decR128 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ128.eval e) = some (decZ129.eval e) := by
  simpa only [decOp128,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp128 decH128 e
def decZ130 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp129 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH129 : decOp129.exec table decZ129 = some decZ130 := by decide +kernel
theorem decR129 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ129.eval e) = some (decZ130.eval e) := by
  simpa only [decOp129,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp129 decH129 e
def decZ131 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp130 : MAction := .steps 64
theorem decH130 : decOp130.exec table decZ130 = some decZ131 := by decide +kernel
theorem decR130 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ130.eval e) = some (decZ131.eval e) := by
  simpa only [decOp130,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp130 decH130 e
def decZ132 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp131 : MAction := .steps 64
theorem decH131 : decOp131.exec table decZ131 = some decZ132 := by decide +kernel
theorem decR131 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ131.eval e) = some (decZ132.eval e) := by
  simpa only [decOp131,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp131 decH131 e
def decZ133 : MZ := ⟨1,(.periodic (b "0110101111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp132 : MAction := .steps 64
theorem decH132 : decOp132.exec table decZ132 = some decZ133 := by decide +kernel
theorem decR132 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ132.eval e) = some (decZ133.eval e) := by
  simpa only [decOp132,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp132 decH132 e
def decZ134 : MZ := ⟨3,(.periodic (b "101110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp133 : MAction := .steps 64
theorem decH133 : decOp133.exec table decZ133 = some decZ134 := by decide +kernel
theorem decR133 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ133.eval e) = some (decZ134.eval e) := by
  simpa only [decOp133,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp133 decH133 e
def decZ135 : MZ := ⟨1,(.periodic (b "0110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp134 : MAction := .steps 8
theorem decH134 : decOp134.exec table decZ134 = some decZ135 := by decide +kernel
theorem decR134 (e : Nat → Nat) : run0 table (clock 0 0 0 0 8 e) (decZ134.eval e) = some (decZ135.eval e) := by
  simpa only [decOp134,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp134 decH134 e
def decZ136 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100011100011100111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp135 : MAction := .right (b "0") (b "11100011100011100") (b "011100") (b "111011") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 1 10
theorem decH135 : decOp135.exec table decZ135 = some decZ136 := by decide +kernel
theorem decR135 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (decZ135.eval e) = some (decZ136.eval e) := by
  simpa only [decOp135,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp135 decH135 e
def decZ137 : MZ := ⟨1,(.periodic (b "0111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp136 : MAction := .steps 20
theorem decH136 : decOp136.exec table decZ136 = some decZ137 := by decide +kernel
theorem decR136 (e : Nat → Nat) : run0 table (clock 0 0 0 0 20 e) (decZ136.eval e) = some (decZ137.eval e) := by
  simpa only [decOp136,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp136 decH136 e
def decZ138 : MZ := ⟨1,(.periodic (b "0") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "11100111111011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp137 : MAction := .right (b "0") (b "11100111") (b "00111") (b "11011") (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))) 2 7
theorem decH137 : decOp137.exec table decZ137 = some decZ138 := by decide +kernel
theorem decR137 (e : Nat → Nat) : run0 table (clock 0 0 7 0 0 e) (decZ137.eval e) = some (decZ138.eval e) := by
  simpa only [decOp137,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp137 decH137 e
def decZ139 : MZ := ⟨1,(.periodic (b "0110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "11100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp138 : MAction := .steps 20
theorem decH138 : decOp138.exec table decZ138 = some decZ139 := by decide +kernel
theorem decR138 (e : Nat → Nat) : run0 table (clock 0 0 0 0 20 e) (decZ138.eval e) = some (decZ139.eval e) := by
  simpa only [decOp138,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp138 decH138 e
def decZ140 : MZ := ⟨1,(.periodic (b "0") (b "11011") 3 (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))))),(.lit (b "11100111111"))⟩

def decOp139 : MAction := .right (b "0") (b "11100111") (b "00111") (b "11011") (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))) (.lit (b "111")) 3 7
theorem decH139 : decOp139.exec table decZ139 = some decZ140 := by decide +kernel
theorem decR139 (e : Nat → Nat) : run0 table (clock 0 0 0 7 0 e) (decZ139.eval e) = some (decZ140.eval e) := by
  simpa only [decOp139,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp139 decH139 e
def decZ141 : MZ := ⟨1,(.periodic (b "110111101111011") (b "11011") 3 (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))))),(.lit (b "111"))⟩

def decOp140 : MAction := .steps 38
theorem decH140 : decOp140.exec table decZ140 = some decZ141 := by decide +kernel
theorem decR140 (e : Nat → Nat) : run0 table (clock 0 0 0 0 38 e) (decZ140.eval e) = some (decZ141.eval e) := by
  simpa only [decOp140,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp140 decH140 e
def decZ142 : MZ := ⟨1,(.periodic (b "110111101111011110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "") (b "00111") 3 (.lit (b "111")))⟩

def decOp141 : MAction := .left (b "110111101111011") (b "") (b "11011") (b "00111") (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))) (.lit (b "111")) 3 9
theorem decH141 : decOp141.exec table decZ141 = some decZ142 := by decide +kernel
theorem decR141 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (decZ141.eval e) = some (decZ142.eval e) := by
  simpa only [decOp141,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp141 decH141 e
def decZ143 : MZ := ⟨1,(.periodic (b "011111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "111001110011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp142 : MAction := .steps 38
theorem decH142 : decOp142.exec table decZ142 = some decZ143 := by decide +kernel
theorem decR142 (e : Nat → Nat) : run0 table (clock 0 0 0 0 38 e) (decZ142.eval e) = some (decZ143.eval e) := by
  simpa only [decOp142,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp142 decH142 e

def decOp143 : MAction := .right (b "0") (b "111001110011100111") (b "00111") (b "11011") (.periodic (b "11111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))) (.lit (b "111")) 3 7
theorem decH143 : decOp143.exec table decZ143 = some decZ144 := by decide +kernel
theorem decR143 (e : Nat → Nat) : run0 table (clock 0 0 0 7 0 e) (decZ143.eval e) = some (decZ144.eval e) := by
  simpa only [decOp143,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp143 decH143 e

theorem decPart128 (e : Nat → Nat) : run0 table (clock 19 10 7 23 441 e) (decZ128.eval e) = some (decZ144.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR128 e) (decR129 e)) (clockJoin (decR130 e) (decR131 e))) (clockJoin (clockJoin (decR132 e) (decR133 e)) (clockJoin (decR134 e) (decR135 e)))) (clockJoin (clockJoin (clockJoin (decR136 e) (decR137 e)) (clockJoin (decR138 e) (decR139 e))) (clockJoin (clockJoin (decR140 e) (decR141 e)) (clockJoin (decR142 e) (decR143 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

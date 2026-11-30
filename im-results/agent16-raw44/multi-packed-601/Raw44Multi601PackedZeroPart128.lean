import Raw44Multi601PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ129 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp128 : MAction := .steps 1
theorem zeroH128 : zeroOp128.exec table zeroZ128 = some zeroZ129 := by decide +kernel
theorem zeroR128 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ128.eval e) = some (zeroZ129.eval e) := by
  simpa only [zeroOp128,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp128 zeroH128 e
def zeroZ130 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp129 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem zeroH129 : zeroOp129.exec table zeroZ129 = some zeroZ130 := by decide +kernel
theorem zeroR129 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (zeroZ129.eval e) = some (zeroZ130.eval e) := by
  simpa only [zeroOp129,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp129 zeroH129 e
def zeroZ131 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp130 : MAction := .steps 64
theorem zeroH130 : zeroOp130.exec table zeroZ130 = some zeroZ131 := by decide +kernel
theorem zeroR130 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ130.eval e) = some (zeroZ131.eval e) := by
  simpa only [zeroOp130,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp130 zeroH130 e
def zeroZ132 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp131 : MAction := .steps 64
theorem zeroH131 : zeroOp131.exec table zeroZ131 = some zeroZ132 := by decide +kernel
theorem zeroR131 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ131.eval e) = some (zeroZ132.eval e) := by
  simpa only [zeroOp131,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp131 zeroH131 e
def zeroZ133 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp132 : MAction := .steps 64
theorem zeroH132 : zeroOp132.exec table zeroZ132 = some zeroZ133 := by decide +kernel
theorem zeroR132 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ132.eval e) = some (zeroZ133.eval e) := by
  simpa only [zeroOp132,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp132 zeroH132 e
def zeroZ134 : MZ := ⟨2,(.periodic (b "0111011111110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp133 : MAction := .steps 64
theorem zeroH133 : zeroOp133.exec table zeroZ133 = some zeroZ134 := by decide +kernel
theorem zeroR133 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ133.eval e) = some (zeroZ134.eval e) := by
  simpa only [zeroOp133,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp133 zeroH133 e
def zeroZ135 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp134 : MAction := .steps 41
theorem zeroH134 : zeroOp134.exec table zeroZ134 = some zeroZ135 := by decide +kernel
theorem zeroR134 (e : Nat → Nat) : run0 table (clock 0 0 0 0 41 e) (zeroZ134.eval e) = some (zeroZ135.eval e) := by
  simpa only [zeroOp134,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp134 zeroH134 e
def zeroZ136 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp135 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH135 : zeroOp135.exec table zeroZ135 = some zeroZ136 := by decide +kernel
theorem zeroR135 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ135.eval e) = some (zeroZ136.eval e) := by
  simpa only [zeroOp135,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp135 zeroH135 e
def zeroZ137 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp136 : MAction := .steps 64
theorem zeroH136 : zeroOp136.exec table zeroZ136 = some zeroZ137 := by decide +kernel
theorem zeroR136 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ136.eval e) = some (zeroZ137.eval e) := by
  simpa only [zeroOp136,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp136 zeroH136 e
def zeroZ138 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp137 : MAction := .steps 1
theorem zeroH137 : zeroOp137.exec table zeroZ137 = some zeroZ138 := by decide +kernel
theorem zeroR137 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ137.eval e) = some (zeroZ138.eval e) := by
  simpa only [zeroOp137,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp137 zeroH137 e
def zeroZ139 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp138 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "1110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem zeroH138 : zeroOp138.exec table zeroZ138 = some zeroZ139 := by decide +kernel
theorem zeroR138 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (zeroZ138.eval e) = some (zeroZ139.eval e) := by
  simpa only [zeroOp138,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp138 zeroH138 e
def zeroZ140 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp139 : MAction := .steps 64
theorem zeroH139 : zeroOp139.exec table zeroZ139 = some zeroZ140 := by decide +kernel
theorem zeroR139 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ139.eval e) = some (zeroZ140.eval e) := by
  simpa only [zeroOp139,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp139 zeroH139 e
def zeroZ141 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp140 : MAction := .steps 64
theorem zeroH140 : zeroOp140.exec table zeroZ140 = some zeroZ141 := by decide +kernel
theorem zeroR140 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ140.eval e) = some (zeroZ141.eval e) := by
  simpa only [zeroOp140,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp140 zeroH140 e
def zeroZ142 : MZ := ⟨3,(.periodic (b "10111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp141 : MAction := .steps 64
theorem zeroH141 : zeroOp141.exec table zeroZ141 = some zeroZ142 := by decide +kernel
theorem zeroR141 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ141.eval e) = some (zeroZ142.eval e) := by
  simpa only [zeroOp141,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp141 zeroH141 e
def zeroZ143 : MZ := ⟨2,(.periodic (b "1111101111101111011111111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp142 : MAction := .steps 64
theorem zeroH142 : zeroOp142.exec table zeroZ142 = some zeroZ143 := by decide +kernel
theorem zeroR142 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ142.eval e) = some (zeroZ143.eval e) := by
  simpa only [zeroOp142,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp142 zeroH142 e

def zeroOp143 : MAction := .steps 12
theorem zeroH143 : zeroOp143.exec table zeroZ143 = some zeroZ144 := by decide +kernel
theorem zeroR143 (e : Nat → Nat) : run0 table (clock 0 0 0 0 12 e) (zeroZ143.eval e) = some (zeroZ144.eval e) := by
  simpa only [zeroOp143,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp143 zeroH143 e

theorem zeroPart128 (e : Nat → Nat) : run0 table (clock 51 0 0 0 631 e) (zeroZ128.eval e) = some (zeroZ144.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR128 e) (zeroR129 e)) (clockJoin (zeroR130 e) (zeroR131 e))) (clockJoin (clockJoin (zeroR132 e) (zeroR133 e)) (clockJoin (zeroR134 e) (zeroR135 e)))) (clockJoin (clockJoin (clockJoin (zeroR136 e) (zeroR137 e)) (clockJoin (zeroR138 e) (zeroR139 e))) (clockJoin (clockJoin (zeroR140 e) (zeroR141 e)) (clockJoin (zeroR142 e) (zeroR143 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

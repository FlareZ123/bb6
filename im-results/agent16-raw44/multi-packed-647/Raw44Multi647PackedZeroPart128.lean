import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ129 : MZ := ⟨1,(.periodic (b "0110101111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp128 : MAction := .steps 64
theorem zeroH128 : zeroOp128.exec table zeroZ128 = some zeroZ129 := by decide +kernel
theorem zeroR128 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ128.eval e) = some (zeroZ129.eval e) := by
  simpa only [zeroOp128,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp128 zeroH128 e
def zeroZ130 : MZ := ⟨3,(.periodic (b "101110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp129 : MAction := .steps 64
theorem zeroH129 : zeroOp129.exec table zeroZ129 = some zeroZ130 := by decide +kernel
theorem zeroR129 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ129.eval e) = some (zeroZ130.eval e) := by
  simpa only [zeroOp129,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp129 zeroH129 e
def zeroZ131 : MZ := ⟨1,(.periodic (b "0110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp130 : MAction := .steps 8
theorem zeroH130 : zeroOp130.exec table zeroZ130 = some zeroZ131 := by decide +kernel
theorem zeroR130 (e : Nat → Nat) : run0 table (clock 0 0 0 0 8 e) (zeroZ130.eval e) = some (zeroZ131.eval e) := by
  simpa only [zeroOp130,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp130 zeroH130 e
def zeroZ132 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "111000111000111111011100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp131 : MAction := .right (b "0") (b "111000111000111") (b "000111") (b "111011") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem zeroH131 : zeroOp131.exec table zeroZ131 = some zeroZ132 := by decide +kernel
theorem zeroR131 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (zeroZ131.eval e) = some (zeroZ132.eval e) := by
  simpa only [zeroOp131,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp131 zeroH131 e
def zeroZ133 : MZ := ⟨1,(.periodic (b "01101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp132 : MAction := .steps 33
theorem zeroH132 : zeroOp132.exec table zeroZ132 = some zeroZ133 := by decide +kernel
theorem zeroR132 (e : Nat → Nat) : run0 table (clock 0 0 0 0 33 e) (zeroZ132.eval e) = some (zeroZ133.eval e) := by
  simpa only [zeroOp132,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp132 zeroH132 e
def zeroZ134 : MZ := ⟨1,(.periodic (b "0") (b "11011") 3 (.periodic (b "1101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "11100111111"))⟩

def zeroOp133 : MAction := .right (b "0") (b "11100111") (b "00111") (b "11011") (.periodic (b "1101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "111")) 3 7
theorem zeroH133 : zeroOp133.exec table zeroZ133 = some zeroZ134 := by decide +kernel
theorem zeroR133 (e : Nat → Nat) : run0 table (clock 0 0 0 7 0 e) (zeroZ133.eval e) = some (zeroZ134.eval e) := by
  simpa only [zeroOp133,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp133 zeroH133 e
def zeroZ135 : MZ := ⟨1,(.periodic (b "110111101111011") (b "11011") 3 (.periodic (b "1101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "111"))⟩

def zeroOp134 : MAction := .steps 38
theorem zeroH134 : zeroOp134.exec table zeroZ134 = some zeroZ135 := by decide +kernel
theorem zeroR134 (e : Nat → Nat) : run0 table (clock 0 0 0 0 38 e) (zeroZ134.eval e) = some (zeroZ135.eval e) := by
  simpa only [zeroOp134,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp134 zeroH134 e
def zeroZ136 : MZ := ⟨1,(.periodic (b "1101111011110111101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp135 : MAction := .left (b "110111101111011") (b "") (b "11011") (b "00111") (.periodic (b "1101011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "111")) 3 9
theorem zeroH135 : zeroOp135.exec table zeroZ135 = some zeroZ136 := by decide +kernel
theorem zeroR135 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (zeroZ135.eval e) = some (zeroZ136.eval e) := by
  simpa only [zeroOp135,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp135 zeroH135 e
def zeroZ137 : MZ := ⟨1,(.periodic (b "0111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "111001110011100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp136 : MAction := .steps 38
theorem zeroH136 : zeroOp136.exec table zeroZ136 = some zeroZ137 := by decide +kernel
theorem zeroR136 (e : Nat → Nat) : run0 table (clock 0 0 0 0 38 e) (zeroZ136.eval e) = some (zeroZ137.eval e) := by
  simpa only [zeroOp136,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp136 zeroH136 e
def zeroZ138 : MZ := ⟨1,(.periodic (b "0") (b "11011") 3 (.periodic (b "111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "111001110011100111111"))⟩

def zeroOp137 : MAction := .right (b "0") (b "111001110011100111") (b "00111") (b "11011") (.periodic (b "111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "111")) 3 7
theorem zeroH137 : zeroOp137.exec table zeroZ137 = some zeroZ138 := by decide +kernel
theorem zeroR137 (e : Nat → Nat) : run0 table (clock 0 0 0 7 0 e) (zeroZ137.eval e) = some (zeroZ138.eval e) := by
  simpa only [zeroOp137,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp137 zeroH137 e
def zeroZ139 : MZ := ⟨1,(.periodic (b "1101111011110111101111011") (b "11011") 3 (.periodic (b "111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.lit (b "111"))⟩

def zeroOp138 : MAction := .steps 52
theorem zeroH138 : zeroOp138.exec table zeroZ138 = some zeroZ139 := by decide +kernel
theorem zeroR138 (e : Nat → Nat) : run0 table (clock 0 0 0 0 52 e) (zeroZ138.eval e) = some (zeroZ139.eval e) := by
  simpa only [zeroOp138,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp138 zeroH138 e
def zeroZ140 : MZ := ⟨1,(.periodic (b "1101111011110111101111011111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp139 : MAction := .left (b "1101111011110111101111011") (b "") (b "11011") (b "00111") (.periodic (b "111111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.lit (b "111")) 3 9
theorem zeroH139 : zeroOp139.exec table zeroZ139 = some zeroZ140 := by decide +kernel
theorem zeroR139 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (zeroZ139.eval e) = some (zeroZ140.eval e) := by
  simpa only [zeroOp139,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp139 zeroH139 e
def zeroZ141 : MZ := ⟨1,(.periodic (b "11111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp140 : MAction := .steps 46
theorem zeroH140 : zeroOp140.exec table zeroZ140 = some zeroZ141 := by decide +kernel
theorem zeroR140 (e : Nat → Nat) : run0 table (clock 0 0 0 0 46 e) (zeroZ140.eval e) = some (zeroZ141.eval e) := by
  simpa only [zeroOp140,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp140 zeroH140 e
def zeroZ142 : MZ := ⟨1,(.periodic (b "11111011111011110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp141 : MAction := .left (b "11111011111011") (b "") (b "111011") (b "111000") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem zeroH141 : zeroOp141.exec table zeroZ141 = some zeroZ142 := by decide +kernel
theorem zeroR141 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (zeroZ141.eval e) = some (zeroZ142.eval e) := by
  simpa only [zeroOp141,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp141 zeroH141 e
def zeroZ143 : MZ := ⟨2,(.periodic (b "011111111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp142 : MAction := .steps 64
theorem zeroH142 : zeroOp142.exec table zeroZ142 = some zeroZ143 := by decide +kernel
theorem zeroR142 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ142.eval e) = some (zeroZ143.eval e) := by
  simpa only [zeroOp142,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp142 zeroH142 e

def zeroOp143 : MAction := .steps 46
theorem zeroH143 : zeroOp143.exec table zeroZ143 = some zeroZ144 := by decide +kernel
theorem zeroR143 (e : Nat → Nat) : run0 table (clock 0 0 0 0 46 e) (zeroZ143.eval e) = some (zeroZ144.eval e) := by
  simpa only [zeroOp143,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp143 zeroH143 e

theorem zeroPart128 (e : Nat → Nat) : run0 table (clock 0 20 0 32 453 e) (zeroZ128.eval e) = some (zeroZ144.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR128 e) (zeroR129 e)) (clockJoin (zeroR130 e) (zeroR131 e))) (clockJoin (clockJoin (zeroR132 e) (zeroR133 e)) (clockJoin (zeroR134 e) (zeroR135 e)))) (clockJoin (clockJoin (clockJoin (zeroR136 e) (zeroR137 e)) (clockJoin (zeroR138 e) (zeroR139 e))) (clockJoin (clockJoin (zeroR140 e) (zeroR141 e)) (clockJoin (zeroR142 e) (zeroR143 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

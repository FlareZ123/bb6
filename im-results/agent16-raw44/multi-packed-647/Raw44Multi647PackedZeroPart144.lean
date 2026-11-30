import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ145 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp144 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH144 : zeroOp144.exec table zeroZ144 = some zeroZ145 := by decide +kernel
theorem zeroR144 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ144.eval e) = some (zeroZ145.eval e) := by
  simpa only [zeroOp144,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp144 zeroH144 e
def zeroZ146 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp145 : MAction := .steps 61
theorem zeroH145 : zeroOp145.exec table zeroZ145 = some zeroZ146 := by decide +kernel
theorem zeroR145 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ145.eval e) = some (zeroZ146.eval e) := by
  simpa only [zeroOp145,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp145 zeroH145 e
def zeroZ147 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp146 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH146 : zeroOp146.exec table zeroZ146 = some zeroZ147 := by decide +kernel
theorem zeroR146 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ146.eval e) = some (zeroZ147.eval e) := by
  simpa only [zeroOp146,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp146 zeroH146 e
def zeroZ148 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp147 : MAction := .steps 64
theorem zeroH147 : zeroOp147.exec table zeroZ147 = some zeroZ148 := by decide +kernel
theorem zeroR147 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ147.eval e) = some (zeroZ148.eval e) := by
  simpa only [zeroOp147,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp147 zeroH147 e
def zeroZ149 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110000001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp148 : MAction := .steps 64
theorem zeroH148 : zeroOp148.exec table zeroZ148 = some zeroZ149 := by decide +kernel
theorem zeroR148 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ148.eval e) = some (zeroZ149.eval e) := by
  simpa only [zeroOp148,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp148 zeroH148 e
def zeroZ150 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "100001110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp149 : MAction := .steps 64
theorem zeroH149 : zeroOp149.exec table zeroZ149 = some zeroZ150 := by decide +kernel
theorem zeroR149 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ149.eval e) = some (zeroZ150.eval e) := by
  simpa only [zeroOp149,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp149 zeroH149 e
def zeroZ151 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp150 : MAction := .steps 53
theorem zeroH150 : zeroOp150.exec table zeroZ150 = some zeroZ151 := by decide +kernel
theorem zeroR150 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (zeroZ150.eval e) = some (zeroZ151.eval e) := by
  simpa only [zeroOp150,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp150 zeroH150 e
def zeroZ152 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp151 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH151 : zeroOp151.exec table zeroZ151 = some zeroZ152 := by decide +kernel
theorem zeroR151 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ151.eval e) = some (zeroZ152.eval e) := by
  simpa only [zeroOp151,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp151 zeroH151 e
def zeroZ153 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp152 : MAction := .steps 61
theorem zeroH152 : zeroOp152.exec table zeroZ152 = some zeroZ153 := by decide +kernel
theorem zeroR152 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ152.eval e) = some (zeroZ153.eval e) := by
  simpa only [zeroOp152,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp152 zeroH152 e
def zeroZ154 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp153 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH153 : zeroOp153.exec table zeroZ153 = some zeroZ154 := by decide +kernel
theorem zeroR153 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ153.eval e) = some (zeroZ154.eval e) := by
  simpa only [zeroOp153,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp153 zeroH153 e
def zeroZ155 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp154 : MAction := .steps 64
theorem zeroH154 : zeroOp154.exec table zeroZ154 = some zeroZ155 := by decide +kernel
theorem zeroR154 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ154.eval e) = some (zeroZ155.eval e) := by
  simpa only [zeroOp154,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp154 zeroH154 e
def zeroZ156 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp155 : MAction := .steps 64
theorem zeroH155 : zeroOp155.exec table zeroZ155 = some zeroZ156 := by decide +kernel
theorem zeroR155 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ155.eval e) = some (zeroZ156.eval e) := by
  simpa only [zeroOp155,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp155 zeroH155 e
def zeroZ157 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp156 : MAction := .steps 64
theorem zeroH156 : zeroOp156.exec table zeroZ156 = some zeroZ157 := by decide +kernel
theorem zeroR156 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ156.eval e) = some (zeroZ157.eval e) := by
  simpa only [zeroOp156,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp156 zeroH156 e
def zeroZ158 : MZ := ⟨1,(.periodic (b "11110101010111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1110011101100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp157 : MAction := .steps 64
theorem zeroH157 : zeroOp157.exec table zeroZ157 = some zeroZ158 := by decide +kernel
theorem zeroR157 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ157.eval e) = some (zeroZ158.eval e) := by
  simpa only [zeroOp157,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp157 zeroH157 e
def zeroZ159 : MZ := ⟨1,(.periodic (b "010111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000011100111001110100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp158 : MAction := .steps 64
theorem zeroH158 : zeroOp158.exec table zeroZ158 = some zeroZ159 := by decide +kernel
theorem zeroR158 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ158.eval e) = some (zeroZ159.eval e) := by
  simpa only [zeroOp158,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp158 zeroH158 e

def zeroOp159 : MAction := .steps 64
theorem zeroH159 : zeroOp159.exec table zeroZ159 = some zeroZ160 := by decide +kernel
theorem zeroR159 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ159.eval e) = some (zeroZ160.eval e) := by
  simpa only [zeroOp159,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp159 zeroH159 e

theorem zeroPart144 (e : Nat → Nat) : run0 table (clock 56 0 0 0 751 e) (zeroZ144.eval e) = some (zeroZ160.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR144 e) (zeroR145 e)) (clockJoin (zeroR146 e) (zeroR147 e))) (clockJoin (clockJoin (zeroR148 e) (zeroR149 e)) (clockJoin (zeroR150 e) (zeroR151 e)))) (clockJoin (clockJoin (clockJoin (zeroR152 e) (zeroR153 e)) (clockJoin (zeroR154 e) (zeroR155 e))) (clockJoin (clockJoin (zeroR156 e) (zeroR157 e)) (clockJoin (zeroR158 e) (zeroR159 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

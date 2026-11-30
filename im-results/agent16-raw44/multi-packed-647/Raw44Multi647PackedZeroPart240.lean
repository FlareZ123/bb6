import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ241 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp240 : MAction := .steps 64
theorem zeroH240 : zeroOp240.exec table zeroZ240 = some zeroZ241 := by decide +kernel
theorem zeroR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ240.eval e) = some (zeroZ241.eval e) := by
  simpa only [zeroOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp240 zeroH240 e
def zeroZ242 : MZ := ⟨2,(.periodic (b "011010111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp241 : MAction := .steps 64
theorem zeroH241 : zeroOp241.exec table zeroZ241 = some zeroZ242 := by decide +kernel
theorem zeroR241 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ241.eval e) = some (zeroZ242.eval e) := by
  simpa only [zeroOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp241 zeroH241 e
def zeroZ243 : MZ := ⟨0,(.periodic (b "010111101011110111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp242 : MAction := .steps 64
theorem zeroH242 : zeroOp242.exec table zeroZ242 = some zeroZ243 := by decide +kernel
theorem zeroR242 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ242.eval e) = some (zeroZ243.eval e) := by
  simpa only [zeroOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp242 zeroH242 e
def zeroZ244 : MZ := ⟨3,(.periodic (b "1111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp243 : MAction := .steps 64
theorem zeroH243 : zeroOp243.exec table zeroZ243 = some zeroZ244 := by decide +kernel
theorem zeroR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ243.eval e) = some (zeroZ244.eval e) := by
  simpa only [zeroOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp243 zeroH243 e
def zeroZ245 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp244 : MAction := .steps 64
theorem zeroH244 : zeroOp244.exec table zeroZ244 = some zeroZ245 := by decide +kernel
theorem zeroR244 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ244.eval e) = some (zeroZ245.eval e) := by
  simpa only [zeroOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp244 zeroH244 e
def zeroZ246 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp245 : MAction := .steps 5
theorem zeroH245 : zeroOp245.exec table zeroZ245 = some zeroZ246 := by decide +kernel
theorem zeroR245 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (zeroZ245.eval e) = some (zeroZ246.eval e) := by
  simpa only [zeroOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp245 zeroH245 e
def zeroZ247 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp246 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH246 : zeroOp246.exec table zeroZ246 = some zeroZ247 := by decide +kernel
theorem zeroR246 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ246.eval e) = some (zeroZ247.eval e) := by
  simpa only [zeroOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp246 zeroH246 e

def zeroOp247 : MAction := .steps 59
theorem zeroH247 : zeroOp247.exec table zeroZ247 = some zeroZ248 := by decide +kernel
theorem zeroR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 59 e) (zeroZ247.eval e) = some (zeroZ248.eval e) := by
  simpa only [zeroOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp247 zeroH247 e

theorem zeroPart240 (e : Nat → Nat) : run0 table (clock 9 0 0 0 384 e) (zeroZ240.eval e) = some (zeroZ248.eval e) :=
  (clockJoin (clockJoin (clockJoin (zeroR240 e) (zeroR241 e)) (clockJoin (zeroR242 e) (zeroR243 e))) (clockJoin (clockJoin (zeroR244 e) (zeroR245 e)) (clockJoin (zeroR246 e) (zeroR247 e))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ241 : MZ := ⟨1,(.periodic (b "1101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp240 : MAction := .steps 64
theorem zeroH240 : zeroOp240.exec table zeroZ240 = some zeroZ241 := by decide +kernel
theorem zeroR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ240.eval e) = some (zeroZ241.eval e) := by
  simpa only [zeroOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp240 zeroH240 e
def zeroZ242 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp241 : MAction := .steps 29
theorem zeroH241 : zeroOp241.exec table zeroZ241 = some zeroZ242 := by decide +kernel
theorem zeroR241 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (zeroZ241.eval e) = some (zeroZ242.eval e) := by
  simpa only [zeroOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp241 zeroH241 e
def zeroZ243 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp242 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH242 : zeroOp242.exec table zeroZ242 = some zeroZ243 := by decide +kernel
theorem zeroR242 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ242.eval e) = some (zeroZ243.eval e) := by
  simpa only [zeroOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp242 zeroH242 e
def zeroZ244 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp243 : MAction := .steps 64
theorem zeroH243 : zeroOp243.exec table zeroZ243 = some zeroZ244 := by decide +kernel
theorem zeroR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ243.eval e) = some (zeroZ244.eval e) := by
  simpa only [zeroOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp243 zeroH243 e
def zeroZ245 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp244 : MAction := .steps 9
theorem zeroH244 : zeroOp244.exec table zeroZ244 = some zeroZ245 := by decide +kernel
theorem zeroR244 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ244.eval e) = some (zeroZ245.eval e) := by
  simpa only [zeroOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp244 zeroH244 e
def zeroZ246 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp245 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH245 : zeroOp245.exec table zeroZ245 = some zeroZ246 := by decide +kernel
theorem zeroR245 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ245.eval e) = some (zeroZ246.eval e) := by
  simpa only [zeroOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp245 zeroH245 e
def zeroZ247 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp246 : MAction := .steps 64
theorem zeroH246 : zeroOp246.exec table zeroZ246 = some zeroZ247 := by decide +kernel
theorem zeroR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ246.eval e) = some (zeroZ247.eval e) := by
  simpa only [zeroOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp246 zeroH246 e
def zeroZ248 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp247 : MAction := .steps 64
theorem zeroH247 : zeroOp247.exec table zeroZ247 = some zeroZ248 := by decide +kernel
theorem zeroR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ247.eval e) = some (zeroZ248.eval e) := by
  simpa only [zeroOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp247 zeroH247 e
def zeroZ249 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp248 : MAction := .steps 64
theorem zeroH248 : zeroOp248.exec table zeroZ248 = some zeroZ249 := by decide +kernel
theorem zeroR248 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ248.eval e) = some (zeroZ249.eval e) := by
  simpa only [zeroOp248,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp248 zeroH248 e
def zeroZ250 : MZ := ⟨0,(.periodic (b "11011110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp249 : MAction := .steps 64
theorem zeroH249 : zeroOp249.exec table zeroZ249 = some zeroZ250 := by decide +kernel
theorem zeroR249 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ249.eval e) = some (zeroZ250.eval e) := by
  simpa only [zeroOp249,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp249 zeroH249 e
def zeroZ251 : MZ := ⟨1,(.periodic (b "111011111110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp250 : MAction := .steps 64
theorem zeroH250 : zeroOp250.exec table zeroZ250 = some zeroZ251 := by decide +kernel
theorem zeroR250 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ250.eval e) = some (zeroZ251.eval e) := by
  simpa only [zeroOp250,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp250 zeroH250 e
def zeroZ252 : MZ := ⟨2,(.periodic (b "0111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp251 : MAction := .steps 64
theorem zeroH251 : zeroOp251.exec table zeroZ251 = some zeroZ252 := by decide +kernel
theorem zeroR251 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ251.eval e) = some (zeroZ252.eval e) := by
  simpa only [zeroOp251,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp251 zeroH251 e
def zeroZ253 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp252 : MAction := .steps 17
theorem zeroH252 : zeroOp252.exec table zeroZ252 = some zeroZ253 := by decide +kernel
theorem zeroR252 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (zeroZ252.eval e) = some (zeroZ253.eval e) := by
  simpa only [zeroOp252,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp252 zeroH252 e
def zeroZ254 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp253 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH253 : zeroOp253.exec table zeroZ253 = some zeroZ254 := by decide +kernel
theorem zeroR253 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ253.eval e) = some (zeroZ254.eval e) := by
  simpa only [zeroOp253,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp253 zeroH253 e
def zeroZ255 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp254 : MAction := .steps 64
theorem zeroH254 : zeroOp254.exec table zeroZ254 = some zeroZ255 := by decide +kernel
theorem zeroR254 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ254.eval e) = some (zeroZ255.eval e) := by
  simpa only [zeroOp254,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp254 zeroH254 e

def zeroOp255 : MAction := .steps 2
theorem zeroH255 : zeroOp255.exec table zeroZ255 = some zeroZ256 := by decide +kernel
theorem zeroR255 (e : Nat → Nat) : run0 table (clock 0 0 0 0 2 e) (zeroZ255.eval e) = some (zeroZ256.eval e) := by
  simpa only [zeroOp255,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp255 zeroH255 e

theorem zeroPart240 (e : Nat → Nat) : run0 table (clock 35 0 0 0 633 e) (zeroZ240.eval e) = some (zeroZ256.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR240 e) (zeroR241 e)) (clockJoin (zeroR242 e) (zeroR243 e))) (clockJoin (clockJoin (zeroR244 e) (zeroR245 e)) (clockJoin (zeroR246 e) (zeroR247 e)))) (clockJoin (clockJoin (clockJoin (zeroR248 e) (zeroR249 e)) (clockJoin (zeroR250 e) (zeroR251 e))) (clockJoin (clockJoin (zeroR252 e) (zeroR253 e)) (clockJoin (zeroR254 e) (zeroR255 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

import Raw44Multi601PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ241 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp240 : MAction := .steps 1
theorem resetH240 : resetOp240.exec table resetZ240 = some resetZ241 := by decide +kernel
theorem resetR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ240.eval e) = some (resetZ241.eval e) := by
  simpa only [resetOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp240 resetH240 e
def resetZ242 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111001110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp241 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "1110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 21
theorem resetH241 : resetOp241.exec table resetZ241 = some resetZ242 := by decide +kernel
theorem resetR241 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ241.eval e) = some (resetZ242.eval e) := by
  simpa only [resetOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp241 resetH241 e
def resetZ243 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp242 : MAction := .steps 64
theorem resetH242 : resetOp242.exec table resetZ242 = some resetZ243 := by decide +kernel
theorem resetR242 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ242.eval e) = some (resetZ243.eval e) := by
  simpa only [resetOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp242 resetH242 e
def resetZ244 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp243 : MAction := .steps 64
theorem resetH243 : resetOp243.exec table resetZ243 = some resetZ244 := by decide +kernel
theorem resetR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ243.eval e) = some (resetZ244.eval e) := by
  simpa only [resetOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp243 resetH243 e
def resetZ245 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "10011100111000001110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp244 : MAction := .steps 64
theorem resetH244 : resetOp244.exec table resetZ244 = some resetZ245 := by decide +kernel
theorem resetR244 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ244.eval e) = some (resetZ245.eval e) := by
  simpa only [resetOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp244 resetH244 e
def resetZ246 : MZ := ⟨1,(.periodic (b "0111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100000111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp245 : MAction := .steps 64
theorem resetH245 : resetOp245.exec table resetZ245 = some resetZ246 := by decide +kernel
theorem resetR245 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ245.eval e) = some (resetZ246.eval e) := by
  simpa only [resetOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp245 resetH245 e
def resetZ247 : MZ := ⟨2,(.periodic (b "0111110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp246 : MAction := .steps 64
theorem resetH246 : resetOp246.exec table resetZ246 = some resetZ247 := by decide +kernel
theorem resetR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ246.eval e) = some (resetZ247.eval e) := by
  simpa only [resetOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp246 resetH246 e
def resetZ248 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp247 : MAction := .steps 31
theorem resetH247 : resetOp247.exec table resetZ247 = some resetZ248 := by decide +kernel
theorem resetR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 31 e) (resetZ247.eval e) = some (resetZ248.eval e) := by
  simpa only [resetOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp247 resetH247 e
def resetZ249 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp248 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH248 : resetOp248.exec table resetZ248 = some resetZ249 := by decide +kernel
theorem resetR248 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ248.eval e) = some (resetZ249.eval e) := by
  simpa only [resetOp248,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp248 resetH248 e
def resetZ250 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp249 : MAction := .steps 64
theorem resetH249 : resetOp249.exec table resetZ249 = some resetZ250 := by decide +kernel
theorem resetR249 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ249.eval e) = some (resetZ250.eval e) := by
  simpa only [resetOp249,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp249 resetH249 e
def resetZ251 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp250 : MAction := .steps 1
theorem resetH250 : resetOp250.exec table resetZ250 = some resetZ251 := by decide +kernel
theorem resetR250 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ250.eval e) = some (resetZ251.eval e) := by
  simpa only [resetOp250,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp250 resetH250 e
def resetZ252 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp251 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 21
theorem resetH251 : resetOp251.exec table resetZ251 = some resetZ252 := by decide +kernel
theorem resetR251 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (resetZ251.eval e) = some (resetZ252.eval e) := by
  simpa only [resetOp251,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp251 resetH251 e
def resetZ253 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp252 : MAction := .steps 64
theorem resetH252 : resetOp252.exec table resetZ252 = some resetZ253 := by decide +kernel
theorem resetR252 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ252.eval e) = some (resetZ253.eval e) := by
  simpa only [resetOp252,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp252 resetH252 e
def resetZ254 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp253 : MAction := .steps 64
theorem resetH253 : resetOp253.exec table resetZ253 = some resetZ254 := by decide +kernel
theorem resetR253 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ253.eval e) = some (resetZ254.eval e) := by
  simpa only [resetOp253,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp253 resetH253 e
def resetZ255 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp254 : MAction := .steps 64
theorem resetH254 : resetOp254.exec table resetZ254 = some resetZ255 := by decide +kernel
theorem resetR254 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ254.eval e) = some (resetZ255.eval e) := by
  simpa only [resetOp254,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp254 resetH254 e

def resetOp255 : MAction := .steps 64
theorem resetH255 : resetOp255.exec table resetZ255 = some resetZ256 := by decide +kernel
theorem resetR255 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ255.eval e) = some (resetZ256.eval e) := by
  simpa only [resetOp255,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp255 resetH255 e

theorem resetPart240 (e : Nat → Nat) : run0 table (clock 51 0 0 0 673 e) (resetZ240.eval e) = some (resetZ256.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR240 e) (resetR241 e)) (clockJoin (resetR242 e) (resetR243 e))) (clockJoin (clockJoin (resetR244 e) (resetR245 e)) (clockJoin (resetR246 e) (resetR247 e)))) (clockJoin (clockJoin (clockJoin (resetR248 e) (resetR249 e)) (clockJoin (resetR250 e) (resetR251 e))) (clockJoin (clockJoin (resetR252 e) (resetR253 e)) (clockJoin (resetR254 e) (resetR255 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

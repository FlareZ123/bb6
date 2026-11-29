import Raw44Multi594PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ241 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp240 : MAction := .steps 29
theorem resetH240 : resetOp240.exec table resetZ240 = some resetZ241 := by decide +kernel
theorem resetR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (resetZ240.eval e) = some (resetZ241.eval e) := by
  simpa only [resetOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp240 resetH240 e
def resetZ242 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp241 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH241 : resetOp241.exec table resetZ241 = some resetZ242 := by decide +kernel
theorem resetR241 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ241.eval e) = some (resetZ242.eval e) := by
  simpa only [resetOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp241 resetH241 e
def resetZ243 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp242 : MAction := .steps 64
theorem resetH242 : resetOp242.exec table resetZ242 = some resetZ243 := by decide +kernel
theorem resetR242 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ242.eval e) = some (resetZ243.eval e) := by
  simpa only [resetOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp242 resetH242 e
def resetZ244 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp243 : MAction := .steps 9
theorem resetH243 : resetOp243.exec table resetZ243 = some resetZ244 := by decide +kernel
theorem resetR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ243.eval e) = some (resetZ244.eval e) := by
  simpa only [resetOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp243 resetH243 e
def resetZ245 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp244 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 17
theorem resetH244 : resetOp244.exec table resetZ244 = some resetZ245 := by decide +kernel
theorem resetR244 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ244.eval e) = some (resetZ245.eval e) := by
  simpa only [resetOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp244 resetH244 e
def resetZ246 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp245 : MAction := .steps 64
theorem resetH245 : resetOp245.exec table resetZ245 = some resetZ246 := by decide +kernel
theorem resetR245 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ245.eval e) = some (resetZ246.eval e) := by
  simpa only [resetOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp245 resetH245 e
def resetZ247 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp246 : MAction := .steps 64
theorem resetH246 : resetOp246.exec table resetZ246 = some resetZ247 := by decide +kernel
theorem resetR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ246.eval e) = some (resetZ247.eval e) := by
  simpa only [resetOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp246 resetH246 e
def resetZ248 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp247 : MAction := .steps 64
theorem resetH247 : resetOp247.exec table resetZ247 = some resetZ248 := by decide +kernel
theorem resetR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ247.eval e) = some (resetZ248.eval e) := by
  simpa only [resetOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp247 resetH247 e
def resetZ249 : MZ := ⟨0,(.periodic (b "11011110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp248 : MAction := .steps 64
theorem resetH248 : resetOp248.exec table resetZ248 = some resetZ249 := by decide +kernel
theorem resetR248 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ248.eval e) = some (resetZ249.eval e) := by
  simpa only [resetOp248,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp248 resetH248 e
def resetZ250 : MZ := ⟨1,(.periodic (b "111011111110111111101111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp249 : MAction := .steps 64
theorem resetH249 : resetOp249.exec table resetZ249 = some resetZ250 := by decide +kernel
theorem resetR249 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ249.eval e) = some (resetZ250.eval e) := by
  simpa only [resetOp249,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp249 resetH249 e
def resetZ251 : MZ := ⟨2,(.periodic (b "0111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp250 : MAction := .steps 64
theorem resetH250 : resetOp250.exec table resetZ250 = some resetZ251 := by decide +kernel
theorem resetR250 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ250.eval e) = some (resetZ251.eval e) := by
  simpa only [resetOp250,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp250 resetH250 e
def resetZ252 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp251 : MAction := .steps 17
theorem resetH251 : resetOp251.exec table resetZ251 = some resetZ252 := by decide +kernel
theorem resetR251 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (resetZ251.eval e) = some (resetZ252.eval e) := by
  simpa only [resetOp251,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp251 resetH251 e
def resetZ253 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp252 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH252 : resetOp252.exec table resetZ252 = some resetZ253 := by decide +kernel
theorem resetR252 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ252.eval e) = some (resetZ253.eval e) := by
  simpa only [resetOp252,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp252 resetH252 e
def resetZ254 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp253 : MAction := .steps 64
theorem resetH253 : resetOp253.exec table resetZ253 = some resetZ254 := by decide +kernel
theorem resetR253 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ253.eval e) = some (resetZ254.eval e) := by
  simpa only [resetOp253,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp253 resetH253 e

def resetOp254 : MAction := .steps 2
theorem resetH254 : resetOp254.exec table resetZ254 = some resetZ255 := by decide +kernel
theorem resetR254 (e : Nat → Nat) : run0 table (clock 0 0 0 0 2 e) (resetZ254.eval e) = some (resetZ255.eval e) := by
  simpa only [resetOp254,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp254 resetH254 e

theorem resetPart240 (e : Nat → Nat) : run0 table (clock 35 0 0 0 569 e) (resetZ240.eval e) = some (resetZ255.eval e) :=
  (clockJoin (clockJoin (clockJoin (resetR240 e) (clockJoin (resetR241 e) (resetR242 e))) (clockJoin (clockJoin (resetR243 e) (resetR244 e)) (clockJoin (resetR245 e) (resetR246 e)))) (clockJoin (clockJoin (clockJoin (resetR247 e) (resetR248 e)) (clockJoin (resetR249 e) (resetR250 e))) (clockJoin (clockJoin (resetR251 e) (resetR252 e)) (clockJoin (resetR253 e) (resetR254 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

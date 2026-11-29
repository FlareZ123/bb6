import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ241 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp240 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH240 : decOp240.exec table decZ240 = some decZ241 := by decide +kernel
theorem decR240 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ240.eval e) = some (decZ241.eval e) := by
  simpa only [decOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp240 decH240 e
def decZ242 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp241 : MAction := .steps 64
theorem decH241 : decOp241.exec table decZ241 = some decZ242 := by decide +kernel
theorem decR241 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ241.eval e) = some (decZ242.eval e) := by
  simpa only [decOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp241 decH241 e
def decZ243 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp242 : MAction := .steps 9
theorem decH242 : decOp242.exec table decZ242 = some decZ243 := by decide +kernel
theorem decR242 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ242.eval e) = some (decZ243.eval e) := by
  simpa only [decOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp242 decH242 e
def decZ244 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp243 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH243 : decOp243.exec table decZ243 = some decZ244 := by decide +kernel
theorem decR243 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ243.eval e) = some (decZ244.eval e) := by
  simpa only [decOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp243 decH243 e
def decZ245 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp244 : MAction := .steps 64
theorem decH244 : decOp244.exec table decZ244 = some decZ245 := by decide +kernel
theorem decR244 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ244.eval e) = some (decZ245.eval e) := by
  simpa only [decOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp244 decH244 e
def decZ246 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp245 : MAction := .steps 64
theorem decH245 : decOp245.exec table decZ245 = some decZ246 := by decide +kernel
theorem decR245 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ245.eval e) = some (decZ246.eval e) := by
  simpa only [decOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp245 decH245 e
def decZ247 : MZ := ⟨3,(.periodic (b "1101011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp246 : MAction := .steps 64
theorem decH246 : decOp246.exec table decZ246 = some decZ247 := by decide +kernel
theorem decR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ246.eval e) = some (decZ247.eval e) := by
  simpa only [decOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp246 decH246 e
def decZ248 : MZ := ⟨1,(.periodic (b "1101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp247 : MAction := .steps 64
theorem decH247 : decOp247.exec table decZ247 = some decZ248 := by decide +kernel
theorem decR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ247.eval e) = some (decZ248.eval e) := by
  simpa only [decOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp247 decH247 e
def decZ249 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp248 : MAction := .steps 29
theorem decH248 : decOp248.exec table decZ248 = some decZ249 := by decide +kernel
theorem decR248 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (decZ248.eval e) = some (decZ249.eval e) := by
  simpa only [decOp248,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp248 decH248 e
def decZ250 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp249 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH249 : decOp249.exec table decZ249 = some decZ250 := by decide +kernel
theorem decR249 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ249.eval e) = some (decZ250.eval e) := by
  simpa only [decOp249,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp249 decH249 e
def decZ251 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp250 : MAction := .steps 64
theorem decH250 : decOp250.exec table decZ250 = some decZ251 := by decide +kernel
theorem decR250 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ250.eval e) = some (decZ251.eval e) := by
  simpa only [decOp250,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp250 decH250 e
def decZ252 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp251 : MAction := .steps 9
theorem decH251 : decOp251.exec table decZ251 = some decZ252 := by decide +kernel
theorem decR251 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ251.eval e) = some (decZ252.eval e) := by
  simpa only [decOp251,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp251 decH251 e
def decZ253 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp252 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH252 : decOp252.exec table decZ252 = some decZ253 := by decide +kernel
theorem decR252 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ252.eval e) = some (decZ253.eval e) := by
  simpa only [decOp252,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp252 decH252 e
def decZ254 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp253 : MAction := .steps 64
theorem decH253 : decOp253.exec table decZ253 = some decZ254 := by decide +kernel
theorem decR253 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ253.eval e) = some (decZ254.eval e) := by
  simpa only [decOp253,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp253 decH253 e
def decZ255 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp254 : MAction := .steps 64
theorem decH254 : decOp254.exec table decZ254 = some decZ255 := by decide +kernel
theorem decR254 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ254.eval e) = some (decZ255.eval e) := by
  simpa only [decOp254,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp254 decH254 e

def decOp255 : MAction := .steps 64
theorem decH255 : decOp255.exec table decZ255 = some decZ256 := by decide +kernel
theorem decR255 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ255.eval e) = some (decZ256.eval e) := by
  simpa only [decOp255,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp255 decH255 e

theorem decPart240 (e : Nat → Nat) : run0 table (clock 52 0 0 0 623 e) (decZ240.eval e) = some (decZ256.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR240 e) (decR241 e)) (clockJoin (decR242 e) (decR243 e))) (clockJoin (clockJoin (decR244 e) (decR245 e)) (clockJoin (decR246 e) (decR247 e)))) (clockJoin (clockJoin (clockJoin (decR248 e) (decR249 e)) (clockJoin (decR250 e) (decR251 e))) (clockJoin (clockJoin (decR252 e) (decR253 e)) (clockJoin (decR254 e) (decR255 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

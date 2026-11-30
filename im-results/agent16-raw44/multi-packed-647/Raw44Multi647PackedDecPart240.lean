import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ241 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp240 : MAction := .steps 64
theorem decH240 : decOp240.exec table decZ240 = some decZ241 := by decide +kernel
theorem decR240 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ240.eval e) = some (decZ241.eval e) := by
  simpa only [decOp240,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp240 decH240 e
def decZ242 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp241 : MAction := .steps 5
theorem decH241 : decOp241.exec table decZ241 = some decZ242 := by decide +kernel
theorem decR241 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (decZ241.eval e) = some (decZ242.eval e) := by
  simpa only [decOp241,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp241 decH241 e
def decZ243 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp242 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH242 : decOp242.exec table decZ242 = some decZ243 := by decide +kernel
theorem decR242 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ242.eval e) = some (decZ243.eval e) := by
  simpa only [decOp242,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp242 decH242 e
def decZ244 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp243 : MAction := .steps 61
theorem decH243 : decOp243.exec table decZ243 = some decZ244 := by decide +kernel
theorem decR243 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ243.eval e) = some (decZ244.eval e) := by
  simpa only [decOp243,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp243 decH243 e
def decZ245 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp244 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH244 : decOp244.exec table decZ244 = some decZ245 := by decide +kernel
theorem decR244 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ244.eval e) = some (decZ245.eval e) := by
  simpa only [decOp244,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp244 decH244 e
def decZ246 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp245 : MAction := .steps 64
theorem decH245 : decOp245.exec table decZ245 = some decZ246 := by decide +kernel
theorem decR245 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ245.eval e) = some (decZ246.eval e) := by
  simpa only [decOp245,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp245 decH245 e
def decZ247 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp246 : MAction := .steps 64
theorem decH246 : decOp246.exec table decZ246 = some decZ247 := by decide +kernel
theorem decR246 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ246.eval e) = some (decZ247.eval e) := by
  simpa only [decOp246,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp246 decH246 e
def decZ248 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp247 : MAction := .steps 64
theorem decH247 : decOp247.exec table decZ247 = some decZ248 := by decide +kernel
theorem decR247 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ247.eval e) = some (decZ248.eval e) := by
  simpa only [decOp247,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp247 decH247 e
def decZ249 : MZ := ⟨2,(.periodic (b "011010111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp248 : MAction := .steps 64
theorem decH248 : decOp248.exec table decZ248 = some decZ249 := by decide +kernel
theorem decR248 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ248.eval e) = some (decZ249.eval e) := by
  simpa only [decOp248,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp248 decH248 e
def decZ250 : MZ := ⟨0,(.periodic (b "010111101011110111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp249 : MAction := .steps 64
theorem decH249 : decOp249.exec table decZ249 = some decZ250 := by decide +kernel
theorem decR249 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ249.eval e) = some (decZ250.eval e) := by
  simpa only [decOp249,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp249 decH249 e
def decZ251 : MZ := ⟨3,(.periodic (b "1111111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp250 : MAction := .steps 64
theorem decH250 : decOp250.exec table decZ250 = some decZ251 := by decide +kernel
theorem decR250 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ250.eval e) = some (decZ251.eval e) := by
  simpa only [decOp250,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp250 decH250 e
def decZ252 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp251 : MAction := .steps 64
theorem decH251 : decOp251.exec table decZ251 = some decZ252 := by decide +kernel
theorem decR251 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ251.eval e) = some (decZ252.eval e) := by
  simpa only [decOp251,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp251 decH251 e
def decZ253 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp252 : MAction := .steps 5
theorem decH252 : decOp252.exec table decZ252 = some decZ253 := by decide +kernel
theorem decR252 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (decZ252.eval e) = some (decZ253.eval e) := by
  simpa only [decOp252,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp252 decH252 e
def decZ254 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp253 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH253 : decOp253.exec table decZ253 = some decZ254 := by decide +kernel
theorem decR253 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ253.eval e) = some (decZ254.eval e) := by
  simpa only [decOp253,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp253 decH253 e

def decOp254 : MAction := .steps 59
theorem decH254 : decOp254.exec table decZ254 = some decZ255 := by decide +kernel
theorem decR254 (e : Nat → Nat) : run0 table (clock 0 0 0 0 59 e) (decZ254.eval e) = some (decZ255.eval e) := by
  simpa only [decOp254,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp254 decH254 e

theorem decPart240 (e : Nat → Nat) : run0 table (clock 37 0 0 0 642 e) (decZ240.eval e) = some (decZ255.eval e) :=
  (clockJoin (clockJoin (clockJoin (decR240 e) (clockJoin (decR241 e) (decR242 e))) (clockJoin (clockJoin (decR243 e) (decR244 e)) (clockJoin (decR245 e) (decR246 e)))) (clockJoin (clockJoin (clockJoin (decR247 e) (decR248 e)) (clockJoin (decR249 e) (decR250 e))) (clockJoin (clockJoin (decR251 e) (decR252 e)) (clockJoin (decR253 e) (decR254 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

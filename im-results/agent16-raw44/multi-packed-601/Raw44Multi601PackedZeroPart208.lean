import Raw44Multi601PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ209 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "11100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp208 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "11100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH208 : zeroOp208.exec table zeroZ208 = some zeroZ209 := by decide +kernel
theorem zeroR208 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ208.eval e) = some (zeroZ209.eval e) := by
  simpa only [zeroOp208,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp208 zeroH208 e
def zeroZ210 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp209 : MAction := .steps 64
theorem zeroH209 : zeroOp209.exec table zeroZ209 = some zeroZ210 := by decide +kernel
theorem zeroR209 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ209.eval e) = some (zeroZ210.eval e) := by
  simpa only [zeroOp209,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp209 zeroH209 e
def zeroZ211 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp210 : MAction := .steps 1
theorem zeroH210 : zeroOp210.exec table zeroZ210 = some zeroZ211 := by decide +kernel
theorem zeroR210 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ210.eval e) = some (zeroZ211.eval e) := by
  simpa only [zeroOp210,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp210 zeroH210 e
def zeroZ212 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp211 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem zeroH211 : zeroOp211.exec table zeroZ211 = some zeroZ212 := by decide +kernel
theorem zeroR211 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (zeroZ211.eval e) = some (zeroZ212.eval e) := by
  simpa only [zeroOp211,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp211 zeroH211 e
def zeroZ213 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp212 : MAction := .steps 64
theorem zeroH212 : zeroOp212.exec table zeroZ212 = some zeroZ213 := by decide +kernel
theorem zeroR212 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ212.eval e) = some (zeroZ213.eval e) := by
  simpa only [zeroOp212,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp212 zeroH212 e
def zeroZ214 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp213 : MAction := .steps 64
theorem zeroH213 : zeroOp213.exec table zeroZ213 = some zeroZ214 := by decide +kernel
theorem zeroR213 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ213.eval e) = some (zeroZ214.eval e) := by
  simpa only [zeroOp213,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp213 zeroH213 e
def zeroZ215 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp214 : MAction := .steps 64
theorem zeroH214 : zeroOp214.exec table zeroZ214 = some zeroZ215 := by decide +kernel
theorem zeroR214 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ214.eval e) = some (zeroZ215.eval e) := by
  simpa only [zeroOp214,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp214 zeroH214 e
def zeroZ216 : MZ := ⟨1,(.periodic (b "101111011110111110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "011101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp215 : MAction := .steps 64
theorem zeroH215 : zeroOp215.exec table zeroZ215 = some zeroZ216 := by decide +kernel
theorem zeroR215 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ215.eval e) = some (zeroZ216.eval e) := by
  simpa only [zeroOp215,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp215 zeroH215 e
def zeroZ217 : MZ := ⟨1,(.periodic (b "101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "000111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp216 : MAction := .steps 64
theorem zeroH216 : zeroOp216.exec table zeroZ216 = some zeroZ217 := by decide +kernel
theorem zeroR216 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ216.eval e) = some (zeroZ217.eval e) := by
  simpa only [zeroOp216,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp216 zeroH216 e
def zeroZ218 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp217 : MAction := .steps 15
theorem zeroH217 : zeroOp217.exec table zeroZ217 = some zeroZ218 := by decide +kernel
theorem zeroR217 (e : Nat → Nat) : run0 table (clock 0 0 0 0 15 e) (zeroZ217.eval e) = some (zeroZ218.eval e) := by
  simpa only [zeroOp217,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp217 zeroH217 e
def zeroZ219 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp218 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH218 : zeroOp218.exec table zeroZ218 = some zeroZ219 := by decide +kernel
theorem zeroR218 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ218.eval e) = some (zeroZ219.eval e) := by
  simpa only [zeroOp218,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp218 zeroH218 e
def zeroZ220 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp219 : MAction := .steps 64
theorem zeroH219 : zeroOp219.exec table zeroZ219 = some zeroZ220 := by decide +kernel
theorem zeroR219 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ219.eval e) = some (zeroZ220.eval e) := by
  simpa only [zeroOp219,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp219 zeroH219 e
def zeroZ221 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp220 : MAction := .steps 1
theorem zeroH220 : zeroOp220.exec table zeroZ220 = some zeroZ221 := by decide +kernel
theorem zeroR220 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ220.eval e) = some (zeroZ221.eval e) := by
  simpa only [zeroOp220,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp220 zeroH220 e
def zeroZ222 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "110011100111001110011100111001110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp221 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "1110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem zeroH221 : zeroOp221.exec table zeroZ221 = some zeroZ222 := by decide +kernel
theorem zeroR221 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (zeroZ221.eval e) = some (zeroZ222.eval e) := by
  simpa only [zeroOp221,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp221 zeroH221 e
def zeroZ223 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp222 : MAction := .steps 64
theorem zeroH222 : zeroOp222.exec table zeroZ222 = some zeroZ223 := by decide +kernel
theorem zeroR222 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ222.eval e) = some (zeroZ223.eval e) := by
  simpa only [zeroOp222,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp222 zeroH222 e

def zeroOp223 : MAction := .steps 64
theorem zeroH223 : zeroOp223.exec table zeroZ223 = some zeroZ224 := by decide +kernel
theorem zeroR223 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ223.eval e) = some (zeroZ224.eval e) := by
  simpa only [zeroOp223,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp223 zeroH223 e

theorem zeroPart208 (e : Nat → Nat) : run0 table (clock 60 0 0 0 593 e) (zeroZ208.eval e) = some (zeroZ224.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR208 e) (zeroR209 e)) (clockJoin (zeroR210 e) (zeroR211 e))) (clockJoin (clockJoin (zeroR212 e) (zeroR213 e)) (clockJoin (zeroR214 e) (zeroR215 e)))) (clockJoin (clockJoin (clockJoin (zeroR216 e) (zeroR217 e)) (clockJoin (zeroR218 e) (zeroR219 e))) (clockJoin (clockJoin (zeroR220 e) (zeroR221 e)) (clockJoin (zeroR222 e) (zeroR223 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

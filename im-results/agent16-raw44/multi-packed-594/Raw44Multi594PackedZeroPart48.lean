import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ49 : MZ := ⟨2,(.periodic (b "0110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "1111110011100011100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp48 : MAction := .steps 64
theorem zeroH48 : zeroOp48.exec table zeroZ48 = some zeroZ49 := by decide +kernel
theorem zeroR48 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ48.eval e) = some (zeroZ49.eval e) := by
  simpa only [zeroOp48,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp48 zeroH48 e
def zeroZ50 : MZ := ⟨1,(.periodic (b "11101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp49 : MAction := .steps 50
theorem zeroH49 : zeroOp49.exec table zeroZ49 = some zeroZ50 := by decide +kernel
theorem zeroR49 (e : Nat → Nat) : run0 table (clock 0 0 0 0 50 e) (zeroZ49.eval e) = some (zeroZ50.eval e) := by
  simpa only [zeroOp49,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp49 zeroH49 e
def zeroZ51 : MZ := ⟨1,(.lit (b "1110111101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp50 : MAction := .left (b "11101111011110111101111011110") (b "") (b "11110") (b "01110") (.lit (b "11")) (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH50 : zeroOp50.exec table zeroZ50 = some zeroZ51 := by decide +kernel
theorem zeroR50 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ50.eval e) = some (zeroZ51.eval e) := by
  simpa only [zeroOp50,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp50 zeroH50 e
def zeroZ52 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "11100111001110011100111001110") (b "01110") 0 (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp51 : MAction := .steps 63
theorem zeroH51 : zeroOp51.exec table zeroZ51 = some zeroZ52 := by decide +kernel
theorem zeroR51 (e : Nat → Nat) : run0 table (clock 0 0 0 0 63 e) (zeroZ51.eval e) = some (zeroZ52.eval e) := by
  simpa only [zeroOp51,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp51 zeroH51 e
def zeroZ53 : MZ := ⟨5,(.periodic (b "1") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp52 : MAction := .right (b "1") (b "11100111001110011100111001110") (b "01110") (b "01111") (.lit (b "011")) (.periodic (b "011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH52 : zeroOp52.exec table zeroZ52 = some zeroZ53 := by decide +kernel
theorem zeroR52 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ52.eval e) = some (zeroZ53.eval e) := by
  simpa only [zeroOp52,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp52 zeroH52 e
def zeroZ54 : MZ := ⟨3,(.periodic (b "1011011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11111001110011101100111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp53 : MAction := .steps 64
theorem zeroH53 : zeroOp53.exec table zeroZ53 = some zeroZ54 := by decide +kernel
theorem zeroR53 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ53.eval e) = some (zeroZ54.eval e) := by
  simpa only [zeroOp53,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp53 zeroH53 e
def zeroZ55 : MZ := ⟨1,(.periodic (b "1011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111111001110011111111100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp54 : MAction := .steps 64
theorem zeroH54 : zeroOp54.exec table zeroZ54 = some zeroZ55 := by decide +kernel
theorem zeroR54 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ54.eval e) = some (zeroZ55.eval e) := by
  simpa only [zeroOp54,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp54 zeroH54 e
def zeroZ56 : MZ := ⟨2,(.periodic (b "011010101011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp55 : MAction := .steps 64
theorem zeroH55 : zeroOp55.exec table zeroZ55 = some zeroZ56 := by decide +kernel
theorem zeroR55 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ55.eval e) = some (zeroZ56.eval e) := by
  simpa only [zeroOp55,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp55 zeroH55 e
def zeroZ57 : MZ := ⟨1,(.periodic (b "1011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp56 : MAction := .steps 64
theorem zeroH56 : zeroOp56.exec table zeroZ56 = some zeroZ57 := by decide +kernel
theorem zeroR56 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ56.eval e) = some (zeroZ57.eval e) := by
  simpa only [zeroOp56,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp56 zeroH56 e
def zeroZ58 : MZ := ⟨3,(.periodic (b "011111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp57 : MAction := .steps 64
theorem zeroH57 : zeroOp57.exec table zeroZ57 = some zeroZ58 := by decide +kernel
theorem zeroR57 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ57.eval e) = some (zeroZ58.eval e) := by
  simpa only [zeroOp57,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp57 zeroH57 e
def zeroZ59 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp58 : MAction := .steps 14
theorem zeroH58 : zeroOp58.exec table zeroZ58 = some zeroZ59 := by decide +kernel
theorem zeroR58 (e : Nat → Nat) : run0 table (clock 0 0 0 0 14 e) (zeroZ58.eval e) = some (zeroZ59.eval e) := by
  simpa only [zeroOp58,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp58 zeroH58 e
def zeroZ60 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp59 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH59 : zeroOp59.exec table zeroZ59 = some zeroZ60 := by decide +kernel
theorem zeroR59 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ59.eval e) = some (zeroZ60.eval e) := by
  simpa only [zeroOp59,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp59 zeroH59 e
def zeroZ61 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp60 : MAction := .steps 64
theorem zeroH60 : zeroOp60.exec table zeroZ60 = some zeroZ61 := by decide +kernel
theorem zeroR60 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ60.eval e) = some (zeroZ61.eval e) := by
  simpa only [zeroOp60,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp60 zeroH60 e
def zeroZ62 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp61 : MAction := .steps 1
theorem zeroH61 : zeroOp61.exec table zeroZ61 = some zeroZ62 := by decide +kernel
theorem zeroR61 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ61.eval e) = some (zeroZ62.eval e) := by
  simpa only [zeroOp61,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp61 zeroH61 e
def zeroZ63 : MZ := ⟨0,(.periodic (b "1") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "110011100111001110011100111000001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp62 : MAction := .right (b "1") (b "11001110011100111001110011100") (b "11100") (b "10111") (.lit (b "1011")) (.periodic (b "0001110011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH62 : zeroOp62.exec table zeroZ62 = some zeroZ63 := by decide +kernel
theorem zeroR62 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ62.eval e) = some (zeroZ63.eval e) := by
  simpa only [zeroOp62,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp62 zeroH62 e

def zeroOp63 : MAction := .steps 64
theorem zeroH63 : zeroOp63.exec table zeroZ63 = some zeroZ64 := by decide +kernel
theorem zeroR63 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ63.eval e) = some (zeroZ64.eval e) := by
  simpa only [zeroOp63,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp63 zeroH63 e

theorem zeroPart48 (e : Nat → Nat) : run0 table (clock 52 0 0 0 640 e) (zeroZ48.eval e) = some (zeroZ64.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR48 e) (zeroR49 e)) (clockJoin (zeroR50 e) (zeroR51 e))) (clockJoin (clockJoin (zeroR52 e) (zeroR53 e)) (clockJoin (zeroR54 e) (zeroR55 e)))) (clockJoin (clockJoin (clockJoin (zeroR56 e) (zeroR57 e)) (clockJoin (zeroR58 e) (zeroR59 e))) (clockJoin (clockJoin (zeroR60 e) (zeroR61 e)) (clockJoin (zeroR62 e) (zeroR63 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ65 : MZ := ⟨0,(.periodic (b "0101111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111000001110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp64 : MAction := .steps 64
theorem zeroH64 : zeroOp64.exec table zeroZ64 = some zeroZ65 := by decide +kernel
theorem zeroR64 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ64.eval e) = some (zeroZ65.eval e) := by
  simpa only [zeroOp64,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp64 zeroH64 e
def zeroZ66 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp65 : MAction := .steps 57
theorem zeroH65 : zeroOp65.exec table zeroZ65 = some zeroZ66 := by decide +kernel
theorem zeroR65 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (zeroZ65.eval e) = some (zeroZ66.eval e) := by
  simpa only [zeroOp65,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp65 zeroH65 e
def zeroZ67 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp66 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH66 : zeroOp66.exec table zeroZ66 = some zeroZ67 := by decide +kernel
theorem zeroR66 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ66.eval e) = some (zeroZ67.eval e) := by
  simpa only [zeroOp66,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp66 zeroH66 e
def zeroZ68 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp67 : MAction := .steps 61
theorem zeroH67 : zeroOp67.exec table zeroZ67 = some zeroZ68 := by decide +kernel
theorem zeroR67 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ67.eval e) = some (zeroZ68.eval e) := by
  simpa only [zeroOp67,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp67 zeroH67 e
def zeroZ69 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp68 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH68 : zeroOp68.exec table zeroZ68 = some zeroZ69 := by decide +kernel
theorem zeroR68 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ68.eval e) = some (zeroZ69.eval e) := by
  simpa only [zeroOp68,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp68 zeroH68 e
def zeroZ70 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111000111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp69 : MAction := .steps 64
theorem zeroH69 : zeroOp69.exec table zeroZ69 = some zeroZ70 := by decide +kernel
theorem zeroR69 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ69.eval e) = some (zeroZ70.eval e) := by
  simpa only [zeroOp69,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp69 zeroH69 e
def zeroZ71 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110111001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp70 : MAction := .steps 64
theorem zeroH70 : zeroOp70.exec table zeroZ70 = some zeroZ71 := by decide +kernel
theorem zeroR70 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ70.eval e) = some (zeroZ71.eval e) := by
  simpa only [zeroOp70,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp70 zeroH70 e
def zeroZ72 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp71 : MAction := .steps 29
theorem zeroH71 : zeroOp71.exec table zeroZ71 = some zeroZ72 := by decide +kernel
theorem zeroR71 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (zeroZ71.eval e) = some (zeroZ72.eval e) := by
  simpa only [zeroOp71,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp71 zeroH71 e
def zeroZ73 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp72 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH72 : zeroOp72.exec table zeroZ72 = some zeroZ73 := by decide +kernel
theorem zeroR72 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ72.eval e) = some (zeroZ73.eval e) := by
  simpa only [zeroOp72,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp72 zeroH72 e
def zeroZ74 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp73 : MAction := .steps 61
theorem zeroH73 : zeroOp73.exec table zeroZ73 = some zeroZ74 := by decide +kernel
theorem zeroR73 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ73.eval e) = some (zeroZ74.eval e) := by
  simpa only [zeroOp73,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp73 zeroH73 e
def zeroZ75 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp74 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH74 : zeroOp74.exec table zeroZ74 = some zeroZ75 := by decide +kernel
theorem zeroR74 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ74.eval e) = some (zeroZ75.eval e) := by
  simpa only [zeroOp74,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp74 zeroH74 e
def zeroZ76 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp75 : MAction := .steps 64
theorem zeroH75 : zeroOp75.exec table zeroZ75 = some zeroZ76 := by decide +kernel
theorem zeroR75 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ75.eval e) = some (zeroZ76.eval e) := by
  simpa only [zeroOp75,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp75 zeroH75 e
def zeroZ77 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111011001110011111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp76 : MAction := .steps 64
theorem zeroH76 : zeroOp76.exec table zeroZ76 = some zeroZ77 := by decide +kernel
theorem zeroR76 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ76.eval e) = some (zeroZ77.eval e) := by
  simpa only [zeroOp76,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp76 zeroH76 e
def zeroZ78 : MZ := ⟨2,(.periodic (b "011011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111111101110011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp77 : MAction := .steps 64
theorem zeroH77 : zeroOp77.exec table zeroZ77 = some zeroZ78 := by decide +kernel
theorem zeroR77 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ77.eval e) = some (zeroZ78.eval e) := by
  simpa only [zeroOp77,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp77 zeroH77 e
def zeroZ79 : MZ := ⟨4,(.periodic (b "1111101111111011110111111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1010011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp78 : MAction := .steps 64
theorem zeroH78 : zeroOp78.exec table zeroZ78 = some zeroZ79 := by decide +kernel
theorem zeroR78 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ78.eval e) = some (zeroZ79.eval e) := by
  simpa only [zeroOp78,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp78 zeroH78 e

def zeroOp79 : MAction := .steps 57
theorem zeroH79 : zeroOp79.exec table zeroZ79 = some zeroZ80 := by decide +kernel
theorem zeroR79 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (zeroZ79.eval e) = some (zeroZ80.eval e) := by
  simpa only [zeroOp79,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp79 zeroH79 e

theorem zeroPart64 (e : Nat → Nat) : run0 table (clock 56 0 0 0 713 e) (zeroZ64.eval e) = some (zeroZ80.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR64 e) (zeroR65 e)) (clockJoin (zeroR66 e) (zeroR67 e))) (clockJoin (clockJoin (zeroR68 e) (zeroR69 e)) (clockJoin (zeroR70 e) (zeroR71 e)))) (clockJoin (clockJoin (clockJoin (zeroR72 e) (zeroR73 e)) (clockJoin (zeroR74 e) (zeroR75 e))) (clockJoin (clockJoin (zeroR76 e) (zeroR77 e)) (clockJoin (zeroR78 e) (zeroR79 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

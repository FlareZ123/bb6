import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ225 : MZ := ⟨1,(.periodic (b "10111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp224 : MAction := .steps 64
theorem zeroH224 : zeroOp224.exec table zeroZ224 = some zeroZ225 := by decide +kernel
theorem zeroR224 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ224.eval e) = some (zeroZ225.eval e) := by
  simpa only [zeroOp224,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp224 zeroH224 e
def zeroZ226 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp225 : MAction := .steps 17
theorem zeroH225 : zeroOp225.exec table zeroZ225 = some zeroZ226 := by decide +kernel
theorem zeroR225 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (zeroZ225.eval e) = some (zeroZ226.eval e) := by
  simpa only [zeroOp225,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp225 zeroH225 e
def zeroZ227 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp226 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH226 : zeroOp226.exec table zeroZ226 = some zeroZ227 := by decide +kernel
theorem zeroR226 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ226.eval e) = some (zeroZ227.eval e) := by
  simpa only [zeroOp226,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp226 zeroH226 e
def zeroZ228 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp227 : MAction := .steps 61
theorem zeroH227 : zeroOp227.exec table zeroZ227 = some zeroZ228 := by decide +kernel
theorem zeroR227 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ227.eval e) = some (zeroZ228.eval e) := by
  simpa only [zeroOp227,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp227 zeroH227 e
def zeroZ229 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp228 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH228 : zeroOp228.exec table zeroZ228 = some zeroZ229 := by decide +kernel
theorem zeroR228 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ228.eval e) = some (zeroZ229.eval e) := by
  simpa only [zeroOp228,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp228 zeroH228 e
def zeroZ230 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp229 : MAction := .steps 64
theorem zeroH229 : zeroOp229.exec table zeroZ229 = some zeroZ230 := by decide +kernel
theorem zeroR229 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ229.eval e) = some (zeroZ230.eval e) := by
  simpa only [zeroOp229,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp229 zeroH229 e
def zeroZ231 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110011100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp230 : MAction := .steps 64
theorem zeroH230 : zeroOp230.exec table zeroZ230 = some zeroZ231 := by decide +kernel
theorem zeroR230 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ230.eval e) = some (zeroZ231.eval e) := by
  simpa only [zeroOp230,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp230 zeroH230 e
def zeroZ232 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp231 : MAction := .steps 64
theorem zeroH231 : zeroOp231.exec table zeroZ231 = some zeroZ232 := by decide +kernel
theorem zeroR231 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ231.eval e) = some (zeroZ232.eval e) := by
  simpa only [zeroOp231,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp231 zeroH231 e
def zeroZ233 : MZ := ⟨2,(.periodic (b "01111101111011110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp232 : MAction := .steps 64
theorem zeroH232 : zeroOp232.exec table zeroZ232 = some zeroZ233 := by decide +kernel
theorem zeroR232 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ232.eval e) = some (zeroZ233.eval e) := by
  simpa only [zeroOp232,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp232 zeroH232 e
def zeroZ234 : MZ := ⟨3,(.periodic (b "0011111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp233 : MAction := .steps 64
theorem zeroH233 : zeroOp233.exec table zeroZ233 = some zeroZ234 := by decide +kernel
theorem zeroR233 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ233.eval e) = some (zeroZ234.eval e) := by
  simpa only [zeroOp233,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp233 zeroH233 e
def zeroZ235 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp234 : MAction := .steps 5
theorem zeroH234 : zeroOp234.exec table zeroZ234 = some zeroZ235 := by decide +kernel
theorem zeroR234 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (zeroZ234.eval e) = some (zeroZ235.eval e) := by
  simpa only [zeroOp234,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp234 zeroH234 e
def zeroZ236 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp235 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH235 : zeroOp235.exec table zeroZ235 = some zeroZ236 := by decide +kernel
theorem zeroR235 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ235.eval e) = some (zeroZ236.eval e) := by
  simpa only [zeroOp235,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp235 zeroH235 e
def zeroZ237 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp236 : MAction := .steps 61
theorem zeroH236 : zeroOp236.exec table zeroZ236 = some zeroZ237 := by decide +kernel
theorem zeroR236 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ236.eval e) = some (zeroZ237.eval e) := by
  simpa only [zeroOp236,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp236 zeroH236 e
def zeroZ238 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp237 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH237 : zeroOp237.exec table zeroZ237 = some zeroZ238 := by decide +kernel
theorem zeroR237 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ237.eval e) = some (zeroZ238.eval e) := by
  simpa only [zeroOp237,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp237 zeroH237 e
def zeroZ239 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp238 : MAction := .steps 64
theorem zeroH238 : zeroOp238.exec table zeroZ238 = some zeroZ239 := by decide +kernel
theorem zeroR238 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ238.eval e) = some (zeroZ239.eval e) := by
  simpa only [zeroOp238,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp238 zeroH238 e

def zeroOp239 : MAction := .steps 64
theorem zeroH239 : zeroOp239.exec table zeroZ239 = some zeroZ240 := by decide +kernel
theorem zeroR239 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ239.eval e) = some (zeroZ240.eval e) := by
  simpa only [zeroOp239,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp239 zeroH239 e

theorem zeroPart224 (e : Nat → Nat) : run0 table (clock 56 0 0 0 656 e) (zeroZ224.eval e) = some (zeroZ240.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR224 e) (zeroR225 e)) (clockJoin (zeroR226 e) (zeroR227 e))) (clockJoin (clockJoin (zeroR228 e) (zeroR229 e)) (clockJoin (zeroR230 e) (zeroR231 e)))) (clockJoin (clockJoin (clockJoin (zeroR232 e) (zeroR233 e)) (clockJoin (zeroR234 e) (zeroR235 e))) (clockJoin (clockJoin (zeroR236 e) (zeroR237 e)) (clockJoin (zeroR238 e) (zeroR239 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

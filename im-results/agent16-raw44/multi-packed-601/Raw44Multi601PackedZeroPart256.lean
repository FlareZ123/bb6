import Raw44Multi601PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ257 : MZ := ⟨0,(.periodic (b "1101011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0001110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp256 : MAction := .steps 64
theorem zeroH256 : zeroOp256.exec table zeroZ256 = some zeroZ257 := by decide +kernel
theorem zeroR256 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ256.eval e) = some (zeroZ257.eval e) := by
  simpa only [zeroOp256,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp256 zeroH256 e
def zeroZ258 : MZ := ⟨1,(.periodic (b "110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp257 : MAction := .steps 64
theorem zeroH257 : zeroOp257.exec table zeroZ257 = some zeroZ258 := by decide +kernel
theorem zeroR257 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ257.eval e) = some (zeroZ258.eval e) := by
  simpa only [zeroOp257,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp257 zeroH257 e
def zeroZ259 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp258 : MAction := .steps 25
theorem zeroH258 : zeroOp258.exec table zeroZ258 = some zeroZ259 := by decide +kernel
theorem zeroR258 (e : Nat → Nat) : run0 table (clock 0 0 0 0 25 e) (zeroZ258.eval e) = some (zeroZ259.eval e) := by
  simpa only [zeroOp258,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp258 zeroH258 e
def zeroZ260 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp259 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH259 : zeroOp259.exec table zeroZ259 = some zeroZ260 := by decide +kernel
theorem zeroR259 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ259.eval e) = some (zeroZ260.eval e) := by
  simpa only [zeroOp259,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp259 zeroH259 e
def zeroZ261 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp260 : MAction := .steps 64
theorem zeroH260 : zeroOp260.exec table zeroZ260 = some zeroZ261 := by decide +kernel
theorem zeroR260 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ260.eval e) = some (zeroZ261.eval e) := by
  simpa only [zeroOp260,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp260 zeroH260 e
def zeroZ262 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp261 : MAction := .steps 1
theorem zeroH261 : zeroOp261.exec table zeroZ261 = some zeroZ262 := by decide +kernel
theorem zeroR261 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ261.eval e) = some (zeroZ262.eval e) := by
  simpa only [zeroOp261,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp261 zeroH261 e
def zeroZ263 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp262 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 21
theorem zeroH262 : zeroOp262.exec table zeroZ262 = some zeroZ263 := by decide +kernel
theorem zeroR262 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (zeroZ262.eval e) = some (zeroZ263.eval e) := by
  simpa only [zeroOp262,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp262 zeroH262 e
def zeroZ264 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp263 : MAction := .steps 64
theorem zeroH263 : zeroOp263.exec table zeroZ263 = some zeroZ264 := by decide +kernel
theorem zeroR263 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ263.eval e) = some (zeroZ264.eval e) := by
  simpa only [zeroOp263,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp263 zeroH263 e
def zeroZ265 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp264 : MAction := .steps 64
theorem zeroH264 : zeroOp264.exec table zeroZ264 = some zeroZ265 := by decide +kernel
theorem zeroR264 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ264.eval e) = some (zeroZ265.eval e) := by
  simpa only [zeroOp264,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp264 zeroH264 e
def zeroZ266 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1001110011100111001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp265 : MAction := .steps 64
theorem zeroH265 : zeroOp265.exec table zeroZ265 = some zeroZ266 := by decide +kernel
theorem zeroR265 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ265.eval e) = some (zeroZ266.eval e) := by
  simpa only [zeroOp265,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp265 zeroH265 e
def zeroZ267 : MZ := ⟨0,(.periodic (b "1101011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "001110110011111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp266 : MAction := .steps 64
theorem zeroH266 : zeroOp266.exec table zeroZ266 = some zeroZ267 := by decide +kernel
theorem zeroR266 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ266.eval e) = some (zeroZ267.eval e) := by
  simpa only [zeroOp266,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp266 zeroH266 e
def zeroZ268 : MZ := ⟨2,(.periodic (b "1010111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111101110011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp267 : MAction := .steps 64
theorem zeroH267 : zeroOp267.exec table zeroZ267 = some zeroZ268 := by decide +kernel
theorem zeroR267 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ267.eval e) = some (zeroZ268.eval e) := by
  simpa only [zeroOp267,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp267 zeroH267 e
def zeroZ269 : MZ := ⟨1,(.periodic (b "11110111111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp268 : MAction := .steps 64
theorem zeroH268 : zeroOp268.exec table zeroZ268 = some zeroZ269 := by decide +kernel
theorem zeroR268 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ268.eval e) = some (zeroZ269.eval e) := by
  simpa only [zeroOp268,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp268 zeroH268 e
def zeroZ270 : MZ := ⟨1,(.periodic (b "0111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "000011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp269 : MAction := .steps 64
theorem zeroH269 : zeroOp269.exec table zeroZ269 = some zeroZ270 := by decide +kernel
theorem zeroR269 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ269.eval e) = some (zeroZ270.eval e) := by
  simpa only [zeroOp269,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp269 zeroH269 e
def zeroZ271 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp270 : MAction := .steps 23
theorem zeroH270 : zeroOp270.exec table zeroZ270 = some zeroZ271 := by decide +kernel
theorem zeroR270 (e : Nat → Nat) : run0 table (clock 0 0 0 0 23 e) (zeroZ270.eval e) = some (zeroZ271.eval e) := by
  simpa only [zeroOp270,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp270 zeroH270 e

def zeroOp271 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "11100111001110011100111001110011100000111000001110011100011100011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH271 : zeroOp271.exec table zeroZ271 = some zeroZ272 := by decide +kernel
theorem zeroR271 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ271.eval e) = some (zeroZ272.eval e) := by
  simpa only [zeroOp271,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp271 zeroH271 e

theorem zeroPart256 (e : Nat → Nat) : run0 table (clock 39 0 0 0 689 e) (zeroZ256.eval e) = some (zeroZ272.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR256 e) (zeroR257 e)) (clockJoin (zeroR258 e) (zeroR259 e))) (clockJoin (clockJoin (zeroR260 e) (zeroR261 e)) (clockJoin (zeroR262 e) (zeroR263 e)))) (clockJoin (clockJoin (clockJoin (zeroR264 e) (zeroR265 e)) (clockJoin (zeroR266 e) (zeroR267 e))) (clockJoin (clockJoin (zeroR268 e) (zeroR269 e)) (clockJoin (zeroR270 e) (zeroR271 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

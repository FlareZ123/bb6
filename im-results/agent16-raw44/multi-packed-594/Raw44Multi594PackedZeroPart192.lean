import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ193 : MZ := ⟨1,(.periodic (b "111110111101111011111110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp192 : MAction := .steps 64
theorem zeroH192 : zeroOp192.exec table zeroZ192 = some zeroZ193 := by decide +kernel
theorem zeroR192 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ192.eval e) = some (zeroZ193.eval e) := by
  simpa only [zeroOp192,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp192 zeroH192 e
def zeroZ194 : MZ := ⟨3,(.periodic (b "001111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp193 : MAction := .steps 64
theorem zeroH193 : zeroOp193.exec table zeroZ193 = some zeroZ194 := by decide +kernel
theorem zeroR193 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ193.eval e) = some (zeroZ194.eval e) := by
  simpa only [zeroOp193,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp193 zeroH193 e
def zeroZ195 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp194 : MAction := .steps 7
theorem zeroH194 : zeroOp194.exec table zeroZ194 = some zeroZ195 := by decide +kernel
theorem zeroR194 (e : Nat → Nat) : run0 table (clock 0 0 0 0 7 e) (zeroZ194.eval e) = some (zeroZ195.eval e) := by
  simpa only [zeroOp194,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp194 zeroH194 e
def zeroZ196 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp195 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH195 : zeroOp195.exec table zeroZ195 = some zeroZ196 := by decide +kernel
theorem zeroR195 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ195.eval e) = some (zeroZ196.eval e) := by
  simpa only [zeroOp195,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp195 zeroH195 e
def zeroZ197 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp196 : MAction := .steps 64
theorem zeroH196 : zeroOp196.exec table zeroZ196 = some zeroZ197 := by decide +kernel
theorem zeroR196 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ196.eval e) = some (zeroZ197.eval e) := by
  simpa only [zeroOp196,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp196 zeroH196 e
def zeroZ198 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp197 : MAction := .steps 9
theorem zeroH197 : zeroOp197.exec table zeroZ197 = some zeroZ198 := by decide +kernel
theorem zeroR197 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ197.eval e) = some (zeroZ198.eval e) := by
  simpa only [zeroOp197,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp197 zeroH197 e
def zeroZ199 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp198 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH198 : zeroOp198.exec table zeroZ198 = some zeroZ199 := by decide +kernel
theorem zeroR198 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ198.eval e) = some (zeroZ199.eval e) := by
  simpa only [zeroOp198,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp198 zeroH198 e
def zeroZ200 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp199 : MAction := .steps 64
theorem zeroH199 : zeroOp199.exec table zeroZ199 = some zeroZ200 := by decide +kernel
theorem zeroR199 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ199.eval e) = some (zeroZ200.eval e) := by
  simpa only [zeroOp199,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp199 zeroH199 e
def zeroZ201 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp200 : MAction := .steps 64
theorem zeroH200 : zeroOp200.exec table zeroZ200 = some zeroZ201 := by decide +kernel
theorem zeroR200 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ200.eval e) = some (zeroZ201.eval e) := by
  simpa only [zeroOp200,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp200 zeroH200 e
def zeroZ202 : MZ := ⟨0,(.periodic (b "01011111011110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp201 : MAction := .steps 64
theorem zeroH201 : zeroOp201.exec table zeroZ201 = some zeroZ202 := by decide +kernel
theorem zeroR201 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ201.eval e) = some (zeroZ202.eval e) := by
  simpa only [zeroOp201,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp201 zeroH201 e
def zeroZ203 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp202 : MAction := .steps 64
theorem zeroH202 : zeroOp202.exec table zeroZ202 = some zeroZ203 := by decide +kernel
theorem zeroR202 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ202.eval e) = some (zeroZ203.eval e) := by
  simpa only [zeroOp202,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp202 zeroH202 e
def zeroZ204 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp203 : MAction := .steps 27
theorem zeroH203 : zeroOp203.exec table zeroZ203 = some zeroZ204 := by decide +kernel
theorem zeroR203 (e : Nat → Nat) : run0 table (clock 0 0 0 0 27 e) (zeroZ203.eval e) = some (zeroZ204.eval e) := by
  simpa only [zeroOp203,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp203 zeroH203 e
def zeroZ205 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp204 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH204 : zeroOp204.exec table zeroZ204 = some zeroZ205 := by decide +kernel
theorem zeroR204 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ204.eval e) = some (zeroZ205.eval e) := by
  simpa only [zeroOp204,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp204 zeroH204 e
def zeroZ206 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp205 : MAction := .steps 64
theorem zeroH205 : zeroOp205.exec table zeroZ205 = some zeroZ206 := by decide +kernel
theorem zeroR205 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ205.eval e) = some (zeroZ206.eval e) := by
  simpa only [zeroOp205,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp205 zeroH205 e
def zeroZ207 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp206 : MAction := .steps 9
theorem zeroH206 : zeroOp206.exec table zeroZ206 = some zeroZ207 := by decide +kernel
theorem zeroR206 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ206.eval e) = some (zeroZ207.eval e) := by
  simpa only [zeroOp206,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp206 zeroH206 e

def zeroOp207 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "0011100111001110011100111000111001110011111101110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH207 : zeroOp207.exec table zeroZ207 = some zeroZ208 := by decide +kernel
theorem zeroR207 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ207.eval e) = some (zeroZ208.eval e) := by
  simpa only [zeroOp207,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp207 zeroH207 e

theorem zeroPart192 (e : Nat → Nat) : run0 table (clock 52 0 0 0 564 e) (zeroZ192.eval e) = some (zeroZ208.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR192 e) (zeroR193 e)) (clockJoin (zeroR194 e) (zeroR195 e))) (clockJoin (clockJoin (zeroR196 e) (zeroR197 e)) (clockJoin (zeroR198 e) (zeroR199 e)))) (clockJoin (clockJoin (clockJoin (zeroR200 e) (zeroR201 e)) (clockJoin (zeroR202 e) (zeroR203 e))) (clockJoin (clockJoin (zeroR204 e) (zeroR205 e)) (clockJoin (zeroR206 e) (zeroR207 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

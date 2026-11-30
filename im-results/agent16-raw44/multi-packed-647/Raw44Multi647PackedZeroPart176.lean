import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ177 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp176 : MAction := .steps 13
theorem zeroH176 : zeroOp176.exec table zeroZ176 = some zeroZ177 := by decide +kernel
theorem zeroR176 (e : Nat → Nat) : run0 table (clock 0 0 0 0 13 e) (zeroZ176.eval e) = some (zeroZ177.eval e) := by
  simpa only [zeroOp176,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp176 zeroH176 e
def zeroZ178 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp177 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH177 : zeroOp177.exec table zeroZ177 = some zeroZ178 := by decide +kernel
theorem zeroR177 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ177.eval e) = some (zeroZ178.eval e) := by
  simpa only [zeroOp177,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp177 zeroH177 e
def zeroZ179 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp178 : MAction := .steps 61
theorem zeroH178 : zeroOp178.exec table zeroZ178 = some zeroZ179 := by decide +kernel
theorem zeroR178 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ178.eval e) = some (zeroZ179.eval e) := by
  simpa only [zeroOp178,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp178 zeroH178 e
def zeroZ180 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp179 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH179 : zeroOp179.exec table zeroZ179 = some zeroZ180 := by decide +kernel
theorem zeroR179 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ179.eval e) = some (zeroZ180.eval e) := by
  simpa only [zeroOp179,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp179 zeroH179 e
def zeroZ181 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp180 : MAction := .steps 64
theorem zeroH180 : zeroOp180.exec table zeroZ180 = some zeroZ181 := by decide +kernel
theorem zeroR180 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ180.eval e) = some (zeroZ181.eval e) := by
  simpa only [zeroOp180,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp180 zeroH180 e
def zeroZ182 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp181 : MAction := .steps 64
theorem zeroH181 : zeroOp181.exec table zeroZ181 = some zeroZ182 := by decide +kernel
theorem zeroR181 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ181.eval e) = some (zeroZ182.eval e) := by
  simpa only [zeroOp181,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp181 zeroH181 e
def zeroZ183 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011101100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp182 : MAction := .steps 64
theorem zeroH182 : zeroOp182.exec table zeroZ182 = some zeroZ183 := by decide +kernel
theorem zeroR182 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ182.eval e) = some (zeroZ183.eval e) := by
  simpa only [zeroOp182,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp182 zeroH182 e
def zeroZ184 : MZ := ⟨5,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp183 : MAction := .steps 64
theorem zeroH183 : zeroOp183.exec table zeroZ183 = some zeroZ184 := by decide +kernel
theorem zeroR183 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ183.eval e) = some (zeroZ184.eval e) := by
  simpa only [zeroOp183,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp183 zeroH183 e
def zeroZ185 : MZ := ⟨0,(.periodic (b "0101111010101011110111101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp184 : MAction := .steps 64
theorem zeroH184 : zeroOp184.exec table zeroZ184 = some zeroZ185 := by decide +kernel
theorem zeroR184 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ184.eval e) = some (zeroZ185.eval e) := by
  simpa only [zeroOp184,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp184 zeroH184 e
def zeroZ186 : MZ := ⟨2,(.periodic (b "0111110111101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100111001110100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp185 : MAction := .steps 64
theorem zeroH185 : zeroOp185.exec table zeroZ185 = some zeroZ186 := by decide +kernel
theorem zeroR185 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ185.eval e) = some (zeroZ186.eval e) := by
  simpa only [zeroOp185,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp185 zeroH185 e
def zeroZ187 : MZ := ⟨1,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp186 : MAction := .steps 64
theorem zeroH186 : zeroOp186.exec table zeroZ186 = some zeroZ187 := by decide +kernel
theorem zeroR186 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ186.eval e) = some (zeroZ187.eval e) := by
  simpa only [zeroOp186,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp186 zeroH186 e
def zeroZ188 : MZ := ⟨1,(.periodic (b "111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp187 : MAction := .steps 64
theorem zeroH187 : zeroOp187.exec table zeroZ187 = some zeroZ188 := by decide +kernel
theorem zeroR187 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ187.eval e) = some (zeroZ188.eval e) := by
  simpa only [zeroOp187,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp187 zeroH187 e
def zeroZ189 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp188 : MAction := .steps 1
theorem zeroH188 : zeroOp188.exec table zeroZ188 = some zeroZ189 := by decide +kernel
theorem zeroR188 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ188.eval e) = some (zeroZ189.eval e) := by
  simpa only [zeroOp188,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp188 zeroH188 e
def zeroZ190 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp189 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH189 : zeroOp189.exec table zeroZ189 = some zeroZ190 := by decide +kernel
theorem zeroR189 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ189.eval e) = some (zeroZ190.eval e) := by
  simpa only [zeroOp189,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp189 zeroH189 e
def zeroZ191 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp190 : MAction := .steps 61
theorem zeroH190 : zeroOp190.exec table zeroZ190 = some zeroZ191 := by decide +kernel
theorem zeroR190 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ190.eval e) = some (zeroZ191.eval e) := by
  simpa only [zeroOp190,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp190 zeroH190 e

def zeroOp191 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111000001110011100111000001110011100111000111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH191 : zeroOp191.exec table zeroZ191 = some zeroZ192 := by decide +kernel
theorem zeroR191 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ191.eval e) = some (zeroZ192.eval e) := by
  simpa only [zeroOp191,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp191 zeroH191 e

theorem zeroPart176 (e : Nat → Nat) : run0 table (clock 56 0 0 0 648 e) (zeroZ176.eval e) = some (zeroZ192.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR176 e) (zeroR177 e)) (clockJoin (zeroR178 e) (zeroR179 e))) (clockJoin (clockJoin (zeroR180 e) (zeroR181 e)) (clockJoin (zeroR182 e) (zeroR183 e)))) (clockJoin (clockJoin (clockJoin (zeroR184 e) (zeroR185 e)) (clockJoin (zeroR186 e) (zeroR187 e))) (clockJoin (clockJoin (zeroR188 e) (zeroR189 e)) (clockJoin (zeroR190 e) (zeroR191 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

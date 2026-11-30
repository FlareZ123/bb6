import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ17 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp16 : MAction := .steps 44
theorem zeroH16 : zeroOp16.exec table zeroZ16 = some zeroZ17 := by decide +kernel
theorem zeroR16 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (zeroZ16.eval e) = some (zeroZ17.eval e) := by
  simpa only [zeroOp16,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp16 zeroH16 e
def zeroZ18 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp17 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH17 : zeroOp17.exec table zeroZ17 = some zeroZ18 := by decide +kernel
theorem zeroR17 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ17.eval e) = some (zeroZ18.eval e) := by
  simpa only [zeroOp17,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp17 zeroH17 e
def zeroZ19 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp18 : MAction := .steps 64
theorem zeroH18 : zeroOp18.exec table zeroZ18 = some zeroZ19 := by decide +kernel
theorem zeroR18 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ18.eval e) = some (zeroZ19.eval e) := by
  simpa only [zeroOp18,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp18 zeroH18 e
def zeroZ20 : MZ := ⟨4,(.periodic (b "1111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "10011100011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp19 : MAction := .steps 64
theorem zeroH19 : zeroOp19.exec table zeroZ19 = some zeroZ20 := by decide +kernel
theorem zeroR19 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ19.eval e) = some (zeroZ20.eval e) := by
  simpa only [zeroOp19,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp19 zeroH19 e
def zeroZ21 : MZ := ⟨1,(.periodic (b "011011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp20 : MAction := .steps 42
theorem zeroH20 : zeroOp20.exec table zeroZ20 = some zeroZ21 := by decide +kernel
theorem zeroR20 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (zeroZ20.eval e) = some (zeroZ21.eval e) := by
  simpa only [zeroOp20,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp20 zeroH20 e
def zeroZ22 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "1110001110000011100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp21 : MAction := .right (b "0") (b "111000111") (b "000111") (b "111011") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem zeroH21 : zeroOp21.exec table zeroZ21 = some zeroZ22 := by decide +kernel
theorem zeroR21 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (zeroZ21.eval e) = some (zeroZ22.eval e) := by
  simpa only [zeroOp21,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp21 zeroH21 e
def zeroZ23 : MZ := ⟨1,(.periodic (b "11011111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))⟩

def zeroOp22 : MAction := .steps 22
theorem zeroH22 : zeroOp22.exec table zeroZ22 = some zeroZ23 := by decide +kernel
theorem zeroR22 (e : Nat → Nat) : run0 table (clock 0 0 0 0 22 e) (zeroZ22.eval e) = some (zeroZ23.eval e) := by
  simpa only [zeroOp22,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp22 zeroH22 e
def zeroZ24 : MZ := ⟨1,(.periodic (b "1101111101111011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp23 : MAction := .left (b "11011111011") (b "") (b "111011") (b "000111") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem zeroH23 : zeroOp23.exec table zeroZ23 = some zeroZ24 := by decide +kernel
theorem zeroR23 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (zeroZ23.eval e) = some (zeroZ24.eval e) := by
  simpa only [zeroOp23,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp23 zeroH23 e
def zeroZ25 : MZ := ⟨3,(.periodic (b "1111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp24 : MAction := .steps 64
theorem zeroH24 : zeroOp24.exec table zeroZ24 = some zeroZ25 := by decide +kernel
theorem zeroR24 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ24.eval e) = some (zeroZ25.eval e) := by
  simpa only [zeroOp24,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp24 zeroH24 e
def zeroZ26 : MZ := ⟨1,(.periodic (b "11110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp25 : MAction := .steps 5
theorem zeroH25 : zeroOp25.exec table zeroZ25 = some zeroZ26 := by decide +kernel
theorem zeroR25 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (zeroZ25.eval e) = some (zeroZ26.eval e) := by
  simpa only [zeroOp25,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp25 zeroH25 e
def zeroZ27 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp26 : MAction := .left (b "11110111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH26 : zeroOp26.exec table zeroZ26 = some zeroZ27 := by decide +kernel
theorem zeroR26 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ26.eval e) = some (zeroZ27.eval e) := by
  simpa only [zeroOp26,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp26 zeroH26 e
def zeroZ28 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111001110011100") (b "11100") 0 (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp27 : MAction := .steps 53
theorem zeroH27 : zeroOp27.exec table zeroZ27 = some zeroZ28 := by decide +kernel
theorem zeroR27 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (zeroZ27.eval e) = some (zeroZ28.eval e) := by
  simpa only [zeroOp27,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp27 zeroH27 e
def zeroZ29 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111001110000001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp28 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH28 : zeroOp28.exec table zeroZ28 = some zeroZ29 := by decide +kernel
theorem zeroR28 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ28.eval e) = some (zeroZ29.eval e) := by
  simpa only [zeroOp28,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp28 zeroH28 e
def zeroZ30 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110000001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp29 : MAction := .steps 64
theorem zeroH29 : zeroOp29.exec table zeroZ29 = some zeroZ30 := by decide +kernel
theorem zeroR29 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ29.eval e) = some (zeroZ30.eval e) := by
  simpa only [zeroOp29,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp29 zeroH29 e
def zeroZ31 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp30 : MAction := .steps 42
theorem zeroH30 : zeroOp30.exec table zeroZ30 = some zeroZ31 := by decide +kernel
theorem zeroR30 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (zeroZ30.eval e) = some (zeroZ31.eval e) := by
  simpa only [zeroOp30,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp30 zeroH30 e

def zeroOp31 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH31 : zeroOp31.exec table zeroZ31 = some zeroZ32 := by decide +kernel
theorem zeroR31 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ31.eval e) = some (zeroZ32.eval e) := by
  simpa only [zeroOp31,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp31 zeroH31 e

theorem zeroPart16 (e : Nat → Nat) : run0 table (clock 56 20 0 0 464 e) (zeroZ16.eval e) = some (zeroZ32.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR16 e) (zeroR17 e)) (clockJoin (zeroR18 e) (zeroR19 e))) (clockJoin (clockJoin (zeroR20 e) (zeroR21 e)) (clockJoin (zeroR22 e) (zeroR23 e)))) (clockJoin (clockJoin (clockJoin (zeroR24 e) (zeroR25 e)) (clockJoin (zeroR26 e) (zeroR27 e))) (clockJoin (clockJoin (zeroR28 e) (zeroR29 e)) (clockJoin (zeroR30 e) (zeroR31 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

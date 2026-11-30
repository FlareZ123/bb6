import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ1 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111") (b "00111") 0 (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp0 : MAction := .steps 1
theorem zeroH0 : zeroOp0.exec table zeroZ0 = some zeroZ1 := by decide +kernel
theorem zeroR0 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (zeroZ0.eval e) = some (zeroZ1.eval e) := by
  simpa only [zeroOp0,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp0 zeroH0 e
def zeroZ2 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp1 : MAction := .right (b "1") (b "111110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00000111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH1 : zeroOp1.exec table zeroZ1 = some zeroZ2 := by decide +kernel
theorem zeroR1 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ1.eval e) = some (zeroZ2.eval e) := by
  simpa only [zeroOp1,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp1 zeroH1 e
def zeroZ3 : MZ := ⟨2,(.periodic (b "011101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000001110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp2 : MAction := .steps 64
theorem zeroH2 : zeroOp2.exec table zeroZ2 = some zeroZ3 := by decide +kernel
theorem zeroR2 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ2.eval e) = some (zeroZ3.eval e) := by
  simpa only [zeroOp2,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp2 zeroH2 e
def zeroZ4 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp3 : MAction := .steps 22
theorem zeroH3 : zeroOp3.exec table zeroZ3 = some zeroZ4 := by decide +kernel
theorem zeroR3 (e : Nat → Nat) : run0 table (clock 0 0 0 0 22 e) (zeroZ3.eval e) = some (zeroZ4.eval e) := by
  simpa only [zeroOp3,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp3 zeroH3 e
def zeroZ5 : MZ := ⟨1,(.lit (b "1111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp4 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH4 : zeroOp4.exec table zeroZ4 = some zeroZ5 := by decide +kernel
theorem zeroR4 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ4.eval e) = some (zeroZ5.eval e) := by
  simpa only [zeroOp4,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp4 zeroH4 e
def zeroZ6 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp5 : MAction := .steps 44
theorem zeroH5 : zeroOp5.exec table zeroZ5 = some zeroZ6 := by decide +kernel
theorem zeroR5 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (zeroZ5.eval e) = some (zeroZ6.eval e) := by
  simpa only [zeroOp5,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp5 zeroH5 e
def zeroZ7 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111100111001110011100011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp6 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH6 : zeroOp6.exec table zeroZ6 = some zeroZ7 := by decide +kernel
theorem zeroR6 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ6.eval e) = some (zeroZ7.eval e) := by
  simpa only [zeroOp6,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp6 zeroH6 e
def zeroZ8 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp7 : MAction := .steps 64
theorem zeroH7 : zeroOp7.exec table zeroZ7 = some zeroZ8 := by decide +kernel
theorem zeroR7 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ7.eval e) = some (zeroZ8.eval e) := by
  simpa only [zeroOp7,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp7 zeroH7 e
def zeroZ9 : MZ := ⟨1,(.periodic (b "1110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp8 : MAction := .steps 18
theorem zeroH8 : zeroOp8.exec table zeroZ8 = some zeroZ9 := by decide +kernel
theorem zeroR8 (e : Nat → Nat) : run0 table (clock 0 0 0 0 18 e) (zeroZ8.eval e) = some (zeroZ9.eval e) := by
  simpa only [zeroOp8,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp8 zeroH8 e
def zeroZ10 : MZ := ⟨1,(.lit (b "11101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp9 : MAction := .left (b "1110111101111011110111101") (b "") (b "11101") (b "01110") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH9 : zeroOp9.exec table zeroZ9 = some zeroZ10 := by decide +kernel
theorem zeroR9 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ9.eval e) = some (zeroZ10.eval e) := by
  simpa only [zeroOp9,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp9 zeroH9 e
def zeroZ11 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "11111001110011100111001110") (b "01110") 0 (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp10 : MAction := .steps 52
theorem zeroH10 : zeroOp10.exec table zeroZ10 = some zeroZ11 := by decide +kernel
theorem zeroR10 (e : Nat → Nat) : run0 table (clock 0 0 0 0 52 e) (zeroZ10.eval e) = some (zeroZ11.eval e) := by
  simpa only [zeroOp10,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp10 zeroH10 e
def zeroZ12 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111110011100111001110011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp11 : MAction := .right (b "1") (b "11111001110011100111001110") (b "01110") (b "11101") (.lit (b "1")) (.periodic (b "1111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH11 : zeroOp11.exec table zeroZ11 = some zeroZ12 := by decide +kernel
theorem zeroR11 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ11.eval e) = some (zeroZ12.eval e) := by
  simpa only [zeroOp11,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp11 zeroH11 e
def zeroZ13 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011101111101110011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp12 : MAction := .steps 64
theorem zeroH12 : zeroOp12.exec table zeroZ12 = some zeroZ13 := by decide +kernel
theorem zeroR12 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ12.eval e) = some (zeroZ13.eval e) := by
  simpa only [zeroOp12,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp12 zeroH12 e
def zeroZ14 : MZ := ⟨1,(.periodic (b "111010111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0000111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp13 : MAction := .steps 64
theorem zeroH13 : zeroOp13.exec table zeroZ13 = some zeroZ14 := by decide +kernel
theorem zeroR13 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ13.eval e) = some (zeroZ14.eval e) := by
  simpa only [zeroOp13,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp13 zeroH13 e
def zeroZ15 : MZ := ⟨1,(.periodic (b "111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp14 : MAction := .steps 34
theorem zeroH14 : zeroOp14.exec table zeroZ14 = some zeroZ15 := by decide +kernel
theorem zeroR14 (e : Nat → Nat) : run0 table (clock 0 0 0 0 34 e) (zeroZ14.eval e) = some (zeroZ15.eval e) := by
  simpa only [zeroOp14,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp14 zeroH14 e

def zeroOp15 : MAction := .left (b "111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH15 : zeroOp15.exec table zeroZ15 = some zeroZ16 := by decide +kernel
theorem zeroR15 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ15.eval e) = some (zeroZ16.eval e) := by
  simpa only [zeroOp15,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp15 zeroH15 e

theorem zeroPart0 (e : Nat → Nat) : run0 table (clock 84 0 0 0 427 e) (zeroZ0.eval e) = some (zeroZ16.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR0 e) (zeroR1 e)) (clockJoin (zeroR2 e) (zeroR3 e))) (clockJoin (clockJoin (zeroR4 e) (zeroR5 e)) (clockJoin (zeroR6 e) (zeroR7 e)))) (clockJoin (clockJoin (clockJoin (zeroR8 e) (zeroR9 e)) (clockJoin (zeroR10 e) (zeroR11 e))) (clockJoin (clockJoin (zeroR12 e) (zeroR13 e)) (clockJoin (zeroR14 e) (zeroR15 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

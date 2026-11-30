import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ17 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp16 : MAction := .steps 44
theorem resetH16 : resetOp16.exec table resetZ16 = some resetZ17 := by decide +kernel
theorem resetR16 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (resetZ16.eval e) = some (resetZ17.eval e) := by
  simpa only [resetOp16,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp16 resetH16 e
def resetZ18 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp17 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH17 : resetOp17.exec table resetZ17 = some resetZ18 := by decide +kernel
theorem resetR17 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ17.eval e) = some (resetZ18.eval e) := by
  simpa only [resetOp17,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp17 resetH17 e
def resetZ19 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp18 : MAction := .steps 64
theorem resetH18 : resetOp18.exec table resetZ18 = some resetZ19 := by decide +kernel
theorem resetR18 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ18.eval e) = some (resetZ19.eval e) := by
  simpa only [resetOp18,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp18 resetH18 e
def resetZ20 : MZ := ⟨4,(.periodic (b "1111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "10011100011100011100011100111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp19 : MAction := .steps 64
theorem resetH19 : resetOp19.exec table resetZ19 = some resetZ20 := by decide +kernel
theorem resetR19 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ19.eval e) = some (resetZ20.eval e) := by
  simpa only [resetOp19,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp19 resetH19 e
def resetZ21 : MZ := ⟨1,(.periodic (b "011011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111") (b "000111") 1 (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp20 : MAction := .steps 42
theorem resetH20 : resetOp20.exec table resetZ20 = some resetZ21 := by decide +kernel
theorem resetR20 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (resetZ20.eval e) = some (resetZ21.eval e) := by
  simpa only [resetOp20,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp20 resetH20 e
def resetZ22 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100011100000011100111") (b "00111") 3 (.lit (b "111")))⟩

def resetOp21 : MAction := .right (b "0") (b "111000111") (b "000111") (b "111011") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "00000011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem resetH21 : resetOp21.exec table resetZ21 = some resetZ22 := by decide +kernel
theorem resetR21 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (resetZ21.eval e) = some (resetZ22.eval e) := by
  simpa only [resetOp21,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp21 resetH21 e
def resetZ23 : MZ := ⟨1,(.periodic (b "11011111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))⟩

def resetOp22 : MAction := .steps 22
theorem resetH22 : resetOp22.exec table resetZ22 = some resetZ23 := by decide +kernel
theorem resetR22 (e : Nat → Nat) : run0 table (clock 0 0 0 0 22 e) (resetZ22.eval e) = some (resetZ23.eval e) := by
  simpa only [resetOp22,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp22 resetH22 e
def resetZ24 : MZ := ⟨1,(.periodic (b "1101111101111011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp23 : MAction := .left (b "11011111011") (b "") (b "111011") (b "000111") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))) 1 10
theorem resetH23 : resetOp23.exec table resetZ23 = some resetZ24 := by decide +kernel
theorem resetR23 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (resetZ23.eval e) = some (resetZ24.eval e) := by
  simpa only [resetOp23,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp23 resetH23 e
def resetZ25 : MZ := ⟨3,(.periodic (b "1111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp24 : MAction := .steps 64
theorem resetH24 : resetOp24.exec table resetZ24 = some resetZ25 := by decide +kernel
theorem resetR24 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ24.eval e) = some (resetZ25.eval e) := by
  simpa only [resetOp24,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp24 resetH24 e
def resetZ26 : MZ := ⟨1,(.periodic (b "11110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp25 : MAction := .steps 5
theorem resetH25 : resetOp25.exec table resetZ25 = some resetZ26 := by decide +kernel
theorem resetR25 (e : Nat → Nat) : run0 table (clock 0 0 0 0 5 e) (resetZ25.eval e) = some (resetZ26.eval e) := by
  simpa only [resetOp25,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp25 resetH25 e
def resetZ27 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp26 : MAction := .left (b "11110111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH26 : resetOp26.exec table resetZ26 = some resetZ27 := by decide +kernel
theorem resetR26 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ26.eval e) = some (resetZ27.eval e) := by
  simpa only [resetOp26,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp26 resetH26 e
def resetZ28 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "111110011100111001110011100") (b "11100") 0 (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp27 : MAction := .steps 53
theorem resetH27 : resetOp27.exec table resetZ27 = some resetZ28 := by decide +kernel
theorem resetR27 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (resetZ27.eval e) = some (resetZ28.eval e) := by
  simpa only [resetOp27,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp27 resetH27 e
def resetZ29 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111001110000001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp28 : MAction := .right (b "1") (b "111110011100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "00001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH28 : resetOp28.exec table resetZ28 = some resetZ29 := by decide +kernel
theorem resetR28 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ28.eval e) = some (resetZ29.eval e) := by
  simpa only [resetOp28,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp28 resetH28 e
def resetZ30 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110000001110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp29 : MAction := .steps 64
theorem resetH29 : resetOp29.exec table resetZ29 = some resetZ30 := by decide +kernel
theorem resetR29 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ29.eval e) = some (resetZ30.eval e) := by
  simpa only [resetOp29,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp29 resetH29 e
def resetZ31 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp30 : MAction := .steps 42
theorem resetH30 : resetOp30.exec table resetZ30 = some resetZ31 := by decide +kernel
theorem resetR30 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (resetZ30.eval e) = some (resetZ31.eval e) := by
  simpa only [resetOp30,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp30 resetH30 e

def resetOp31 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "1111110011100011100011100011100111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH31 : resetOp31.exec table resetZ31 = some resetZ32 := by decide +kernel
theorem resetR31 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ31.eval e) = some (resetZ32.eval e) := by
  simpa only [resetOp31,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp31 resetH31 e

theorem resetPart16 (e : Nat → Nat) : run0 table (clock 56 20 0 0 464 e) (resetZ16.eval e) = some (resetZ32.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR16 e) (resetR17 e)) (clockJoin (resetR18 e) (resetR19 e))) (clockJoin (clockJoin (resetR20 e) (resetR21 e)) (clockJoin (resetR22 e) (resetR23 e)))) (clockJoin (clockJoin (clockJoin (resetR24 e) (resetR25 e)) (clockJoin (resetR26 e) (resetR27 e))) (clockJoin (clockJoin (resetR28 e) (resetR29 e)) (clockJoin (resetR30 e) (resetR31 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ17 : MZ := ⟨2,(.lit (b "11")),(.periodic (b "1111100111001110011100") (b "11100") 0 (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp16 : MAction := .steps 44
theorem decH16 : decOp16.exec table decZ16 = some decZ17 := by decide +kernel
theorem decR16 (e : Nat → Nat) : run0 table (clock 0 0 0 0 44 e) (decZ16.eval e) = some (decZ17.eval e) := by
  simpa only [decOp16,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp16 decH16 e
def decZ18 : MZ := ⟨2,(.periodic (b "1") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11111001110011100111000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp17 : MAction := .right (b "1") (b "1111100111001110011100") (b "11100") (b "11101") (.lit (b "1")) (.periodic (b "0001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH17 : decOp17.exec table decZ17 = some decZ18 := by decide +kernel
theorem decR17 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ17.eval e) = some (decZ18.eval e) := by
  simpa only [decOp17,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp17 decH17 e
def decZ19 : MZ := ⟨0,(.periodic (b "110101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000001111110111010011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp18 : MAction := .steps 64
theorem decH18 : decOp18.exec table decZ18 = some decZ19 := by decide +kernel
theorem decR18 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ18.eval e) = some (decZ19.eval e) := by
  simpa only [decOp18,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp18 decH18 e
def decZ20 : MZ := ⟨4,(.periodic (b "1111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "10011100011100011100011100111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp19 : MAction := .steps 64
theorem decH19 : decOp19.exec table decZ19 = some decZ20 := by decide +kernel
theorem decR19 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ19.eval e) = some (decZ20.eval e) := by
  simpa only [decOp19,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp19 decH19 e
def decZ21 : MZ := ⟨1,(.periodic (b "011011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111000111") (b "000111") 1 (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp20 : MAction := .steps 42
theorem decH20 : decOp20.exec table decZ20 = some decZ21 := by decide +kernel
theorem decR20 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (decZ20.eval e) = some (decZ21.eval e) := by
  simpa only [decOp20,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp20 decH20 e
def decZ22 : MZ := ⟨1,(.periodic (b "0") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100011100111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp21 : MAction := .right (b "0") (b "111000111") (b "000111") (b "111011") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "00111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111")))) 1 10
theorem decH21 : decOp21.exec table decZ21 = some decZ22 := by decide +kernel
theorem decR21 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (decZ21.eval e) = some (decZ22.eval e) := by
  simpa only [decOp21,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp21 decH21 e
def decZ23 : MZ := ⟨1,(.periodic (b "0111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "11100111") (b "00111") 2 (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp22 : MAction := .steps 10
theorem decH22 : decOp22.exec table decZ22 = some decZ23 := by decide +kernel
theorem decR22 (e : Nat → Nat) : run0 table (clock 0 0 0 0 10 e) (decZ22.eval e) = some (decZ23.eval e) := by
  simpa only [decOp22,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp22 decH22 e
def decZ24 : MZ := ⟨1,(.periodic (b "0") (b "11011") 2 (.periodic (b "111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "111001110000011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp23 : MAction := .right (b "0") (b "11100111") (b "00111") (b "11011") (.periodic (b "111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.periodic (b "0000011100111") (b "00111") 3 (.lit (b "111"))) 2 7
theorem decH23 : decOp23.exec table decZ23 = some decZ24 := by decide +kernel
theorem decR23 (e : Nat → Nat) : run0 table (clock 0 0 7 0 0 e) (decZ23.eval e) = some (decZ24.eval e) := by
  simpa only [decOp23,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp23 decH23 e
def decZ25 : MZ := ⟨1,(.periodic (b "1101111011") (b "11011") 2 (.periodic (b "111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))))),(.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp24 : MAction := .steps 19
theorem decH24 : decOp24.exec table decZ24 = some decZ25 := by decide +kernel
theorem decR24 (e : Nat → Nat) : run0 table (clock 0 0 0 0 19 e) (decZ24.eval e) = some (decZ25.eval e) := by
  simpa only [decOp24,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp24 decH24 e
def decZ26 : MZ := ⟨1,(.periodic (b "1101111011111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp25 : MAction := .left (b "1101111011") (b "") (b "11011") (b "00111") (.periodic (b "111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))) (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))) 2 9
theorem decH25 : decOp25.exec table decZ25 = some decZ26 := by decide +kernel
theorem decR25 (e : Nat → Nat) : run0 table (clock 0 0 9 0 0 e) (decZ25.eval e) = some (decZ26.eval e) := by
  simpa only [decOp25,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp25 decH25 e
def decZ27 : MZ := ⟨1,(.periodic (b "1111011111011") (b "111011") 1 (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1")))),(.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp26 : MAction := .steps 7
theorem decH26 : decOp26.exec table decZ26 = some decZ27 := by decide +kernel
theorem decR26 (e : Nat → Nat) : run0 table (clock 0 0 0 0 7 e) (decZ26.eval e) = some (decZ27.eval e) := by
  simpa only [decOp26,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp26 decH26 e
def decZ28 : MZ := ⟨1,(.periodic (b "111101111101111011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp27 : MAction := .left (b "1111011111011") (b "") (b "111011") (b "011100") (.periodic (b "11011111011111011111011110111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))) (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 1 10
theorem decH27 : decOp27.exec table decZ27 = some decZ28 := by decide +kernel
theorem decR27 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (decZ27.eval e) = some (decZ28.eval e) := by
  simpa only [decOp27,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp27 decH27 e
def decZ29 : MZ := ⟨3,(.periodic (b "001111111110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp28 : MAction := .steps 64
theorem decH28 : decOp28.exec table decZ28 = some decZ29 := by decide +kernel
theorem decR28 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ28.eval e) = some (decZ29.eval e) := by
  simpa only [decOp28,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp28 decH28 e
def decZ30 : MZ := ⟨1,(.periodic (b "11110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp29 : MAction := .steps 7
theorem decH29 : decOp29.exec table decZ29 = some decZ30 := by decide +kernel
theorem decR29 (e : Nat → Nat) : run0 table (clock 0 0 0 0 7 e) (decZ29.eval e) = some (decZ30.eval e) := by
  simpa only [decOp29,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp29 decH29 e
def decZ31 : MZ := ⟨1,(.lit (b "111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "0000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp30 : MAction := .left (b "11110111101111011110111101") (b "") (b "11101") (b "11100") (.lit (b "1")) (.periodic (b "0000111001110001110001110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH30 : decOp30.exec table decZ30 = some decZ31 := by decide +kernel
theorem decR30 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ30.eval e) = some (decZ31.eval e) := by
  simpa only [decOp30,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp30 decH30 e

def decOp31 : MAction := .steps 53
theorem decH31 : decOp31.exec table decZ31 = some decZ32 := by decide +kernel
theorem decR31 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (decZ31.eval e) = some (decZ32.eval e) := by
  simpa only [decOp31,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp31 decH31 e

theorem decPart16 (e : Nat → Nat) : run0 table (clock 28 20 16 0 374 e) (decZ16.eval e) = some (decZ32.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR16 e) (decR17 e)) (clockJoin (decR18 e) (decR19 e))) (clockJoin (clockJoin (decR20 e) (decR21 e)) (clockJoin (decR22 e) (decR23 e)))) (clockJoin (clockJoin (clockJoin (decR24 e) (decR25 e)) (clockJoin (decR26 e) (decR27 e))) (clockJoin (clockJoin (decR28 e) (decR29 e)) (clockJoin (decR30 e) (decR31 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

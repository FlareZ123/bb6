import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ177 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp176 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH176 : resetOp176.exec table resetZ176 = some resetZ177 := by decide +kernel
theorem resetR176 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ176.eval e) = some (resetZ177.eval e) := by
  simpa only [resetOp176,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp176 resetH176 e
def resetZ178 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp177 : MAction := .steps 61
theorem resetH177 : resetOp177.exec table resetZ177 = some resetZ178 := by decide +kernel
theorem resetR177 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ177.eval e) = some (resetZ178.eval e) := by
  simpa only [resetOp177,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp177 resetH177 e
def resetZ179 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp178 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH178 : resetOp178.exec table resetZ178 = some resetZ179 := by decide +kernel
theorem resetR178 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ178.eval e) = some (resetZ179.eval e) := by
  simpa only [resetOp178,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp178 resetH178 e
def resetZ180 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp179 : MAction := .steps 64
theorem resetH179 : resetOp179.exec table resetZ179 = some resetZ180 := by decide +kernel
theorem resetR179 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ179.eval e) = some (resetZ180.eval e) := by
  simpa only [resetOp179,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp179 resetH179 e
def resetZ181 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp180 : MAction := .steps 64
theorem resetH180 : resetOp180.exec table resetZ180 = some resetZ181 := by decide +kernel
theorem resetR180 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ180.eval e) = some (resetZ181.eval e) := by
  simpa only [resetOp180,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp180 resetH180 e
def resetZ182 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp181 : MAction := .steps 64
theorem resetH181 : resetOp181.exec table resetZ181 = some resetZ182 := by decide +kernel
theorem resetR181 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ181.eval e) = some (resetZ182.eval e) := by
  simpa only [resetOp181,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp181 resetH181 e
def resetZ183 : MZ := ⟨5,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp182 : MAction := .steps 64
theorem resetH182 : resetOp182.exec table resetZ182 = some resetZ183 := by decide +kernel
theorem resetR182 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ182.eval e) = some (resetZ183.eval e) := by
  simpa only [resetOp182,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp182 resetH182 e
def resetZ184 : MZ := ⟨0,(.periodic (b "0101111010101011110111101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp183 : MAction := .steps 64
theorem resetH183 : resetOp183.exec table resetZ183 = some resetZ184 := by decide +kernel
theorem resetR183 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ183.eval e) = some (resetZ184.eval e) := by
  simpa only [resetOp183,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp183 resetH183 e
def resetZ185 : MZ := ⟨2,(.periodic (b "0111110111101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1110011100111010011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp184 : MAction := .steps 64
theorem resetH184 : resetOp184.exec table resetZ184 = some resetZ185 := by decide +kernel
theorem resetR184 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ184.eval e) = some (resetZ185.eval e) := by
  simpa only [resetOp184,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp184 resetH184 e
def resetZ186 : MZ := ⟨1,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp185 : MAction := .steps 64
theorem resetH185 : resetOp185.exec table resetZ185 = some resetZ186 := by decide +kernel
theorem resetR185 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ185.eval e) = some (resetZ186.eval e) := by
  simpa only [resetOp185,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp185 resetH185 e
def resetZ187 : MZ := ⟨1,(.periodic (b "111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp186 : MAction := .steps 64
theorem resetH186 : resetOp186.exec table resetZ186 = some resetZ187 := by decide +kernel
theorem resetR186 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ186.eval e) = some (resetZ187.eval e) := by
  simpa only [resetOp186,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp186 resetH186 e
def resetZ188 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp187 : MAction := .steps 1
theorem resetH187 : resetOp187.exec table resetZ187 = some resetZ188 := by decide +kernel
theorem resetR187 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (resetZ187.eval e) = some (resetZ188.eval e) := by
  simpa only [resetOp187,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp187 resetH187 e
def resetZ189 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp188 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH188 : resetOp188.exec table resetZ188 = some resetZ189 := by decide +kernel
theorem resetR188 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ188.eval e) = some (resetZ189.eval e) := by
  simpa only [resetOp188,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp188 resetH188 e
def resetZ190 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp189 : MAction := .steps 61
theorem resetH189 : resetOp189.exec table resetZ189 = some resetZ190 := by decide +kernel
theorem resetR189 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ189.eval e) = some (resetZ190.eval e) := by
  simpa only [resetOp189,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp189 resetH189 e
def resetZ191 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp190 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110011100000111001110011100000111001110011100011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH190 : resetOp190.exec table resetZ190 = some resetZ191 := by decide +kernel
theorem resetR190 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ190.eval e) = some (resetZ191.eval e) := by
  simpa only [resetOp190,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp190 resetH190 e

def resetOp191 : MAction := .steps 64
theorem resetH191 : resetOp191.exec table resetZ191 = some resetZ192 := by decide +kernel
theorem resetR191 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ191.eval e) = some (resetZ192.eval e) := by
  simpa only [resetOp191,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp191 resetH191 e

theorem resetPart176 (e : Nat → Nat) : run0 table (clock 56 0 0 0 699 e) (resetZ176.eval e) = some (resetZ192.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR176 e) (resetR177 e)) (clockJoin (resetR178 e) (resetR179 e))) (clockJoin (clockJoin (resetR180 e) (resetR181 e)) (clockJoin (resetR182 e) (resetR183 e)))) (clockJoin (clockJoin (clockJoin (resetR184 e) (resetR185 e)) (clockJoin (resetR186 e) (resetR187 e))) (clockJoin (clockJoin (resetR188 e) (resetR189 e)) (clockJoin (resetR190 e) (resetR191 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

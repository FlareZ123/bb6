import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ177 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp176 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH176 : decOp176.exec table decZ176 = some decZ177 := by decide +kernel
theorem decR176 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ176.eval e) = some (decZ177.eval e) := by
  simpa only [decOp176,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp176 decH176 e
def decZ178 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp177 : MAction := .steps 61
theorem decH177 : decOp177.exec table decZ177 = some decZ178 := by decide +kernel
theorem decR177 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ177.eval e) = some (decZ178.eval e) := by
  simpa only [decOp177,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp177 decH177 e
def decZ179 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp178 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH178 : decOp178.exec table decZ178 = some decZ179 := by decide +kernel
theorem decR178 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ178.eval e) = some (decZ179.eval e) := by
  simpa only [decOp178,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp178 decH178 e
def decZ180 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp179 : MAction := .steps 64
theorem decH179 : decOp179.exec table decZ179 = some decZ180 := by decide +kernel
theorem decR179 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ179.eval e) = some (decZ180.eval e) := by
  simpa only [decOp179,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp179 decH179 e
def decZ181 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp180 : MAction := .steps 64
theorem decH180 : decOp180.exec table decZ180 = some decZ181 := by decide +kernel
theorem decR180 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ180.eval e) = some (decZ181.eval e) := by
  simpa only [decOp180,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp180 decH180 e
def decZ182 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp181 : MAction := .steps 64
theorem decH181 : decOp181.exec table decZ181 = some decZ182 := by decide +kernel
theorem decR181 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ181.eval e) = some (decZ182.eval e) := by
  simpa only [decOp181,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp181 decH181 e
def decZ183 : MZ := ⟨3,(.periodic (b "01111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp182 : MAction := .steps 64
theorem decH182 : decOp182.exec table decZ182 = some decZ183 := by decide +kernel
theorem decR182 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ182.eval e) = some (decZ183.eval e) := by
  simpa only [decOp182,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp182 decH182 e
def decZ184 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp183 : MAction := .steps 13
theorem decH183 : decOp183.exec table decZ183 = some decZ184 := by decide +kernel
theorem decR183 (e : Nat → Nat) : run0 table (clock 0 0 0 0 13 e) (decZ183.eval e) = some (decZ184.eval e) := by
  simpa only [decOp183,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp183 decH183 e
def decZ185 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp184 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH184 : decOp184.exec table decZ184 = some decZ185 := by decide +kernel
theorem decR184 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ184.eval e) = some (decZ185.eval e) := by
  simpa only [decOp184,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp184 decH184 e
def decZ186 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp185 : MAction := .steps 61
theorem decH185 : decOp185.exec table decZ185 = some decZ186 := by decide +kernel
theorem decR185 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ185.eval e) = some (decZ186.eval e) := by
  simpa only [decOp185,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp185 decH185 e
def decZ187 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp186 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH186 : decOp186.exec table decZ186 = some decZ187 := by decide +kernel
theorem decR186 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ186.eval e) = some (decZ187.eval e) := by
  simpa only [decOp186,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp186 decH186 e
def decZ188 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp187 : MAction := .steps 64
theorem decH187 : decOp187.exec table decZ187 = some decZ188 := by decide +kernel
theorem decR187 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ187.eval e) = some (decZ188.eval e) := by
  simpa only [decOp187,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp187 decH187 e
def decZ189 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp188 : MAction := .steps 64
theorem decH188 : decOp188.exec table decZ188 = some decZ189 := by decide +kernel
theorem decR188 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ188.eval e) = some (decZ189.eval e) := by
  simpa only [decOp188,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp188 decH188 e
def decZ190 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp189 : MAction := .steps 64
theorem decH189 : decOp189.exec table decZ189 = some decZ190 := by decide +kernel
theorem decR189 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ189.eval e) = some (decZ190.eval e) := by
  simpa only [decOp189,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp189 decH189 e
def decZ191 : MZ := ⟨5,(.periodic (b "101111011111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp190 : MAction := .steps 64
theorem decH190 : decOp190.exec table decZ190 = some decZ191 := by decide +kernel
theorem decR190 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ190.eval e) = some (decZ191.eval e) := by
  simpa only [decOp190,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp190 decH190 e

def decOp191 : MAction := .steps 64
theorem decH191 : decOp191.exec table decZ191 = some decZ192 := by decide +kernel
theorem decR191 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ191.eval e) = some (decZ192.eval e) := by
  simpa only [decOp191,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp191 decH191 e

theorem decPart176 (e : Nat → Nat) : run0 table (clock 56 0 0 0 711 e) (decZ176.eval e) = some (decZ192.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR176 e) (decR177 e)) (clockJoin (decR178 e) (decR179 e))) (clockJoin (clockJoin (decR180 e) (decR181 e)) (clockJoin (decR182 e) (decR183 e)))) (clockJoin (clockJoin (clockJoin (decR184 e) (decR185 e)) (clockJoin (decR186 e) (decR187 e))) (clockJoin (clockJoin (decR188 e) (decR189 e)) (clockJoin (decR190 e) (decR191 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

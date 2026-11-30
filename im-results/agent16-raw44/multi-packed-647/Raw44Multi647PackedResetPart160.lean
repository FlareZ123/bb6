import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ161 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp160 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH160 : resetOp160.exec table resetZ160 = some resetZ161 := by decide +kernel
theorem resetR160 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ160.eval e) = some (resetZ161.eval e) := by
  simpa only [resetOp160,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp160 resetH160 e
def resetZ162 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp161 : MAction := .steps 61
theorem resetH161 : resetOp161.exec table resetZ161 = some resetZ162 := by decide +kernel
theorem resetR161 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ161.eval e) = some (resetZ162.eval e) := by
  simpa only [resetOp161,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp161 resetH161 e
def resetZ163 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp162 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH162 : resetOp162.exec table resetZ162 = some resetZ163 := by decide +kernel
theorem resetR162 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ162.eval e) = some (resetZ163.eval e) := by
  simpa only [resetOp162,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp162 resetH162 e
def resetZ164 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp163 : MAction := .steps 64
theorem resetH163 : resetOp163.exec table resetZ163 = some resetZ164 := by decide +kernel
theorem resetR163 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ163.eval e) = some (resetZ164.eval e) := by
  simpa only [resetOp163,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp163 resetH163 e
def resetZ165 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp164 : MAction := .steps 64
theorem resetH164 : resetOp164.exec table resetZ164 = some resetZ165 := by decide +kernel
theorem resetR164 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ164.eval e) = some (resetZ165.eval e) := by
  simpa only [resetOp164,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp164 resetH164 e
def resetZ166 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "100011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp165 : MAction := .steps 64
theorem resetH165 : resetOp165.exec table resetZ165 = some resetZ166 := by decide +kernel
theorem resetR165 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ165.eval e) = some (resetZ166.eval e) := by
  simpa only [resetOp165,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp165 resetH165 e
def resetZ167 : MZ := ⟨1,(.periodic (b "11110111110111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp166 : MAction := .steps 64
theorem resetH166 : resetOp166.exec table resetZ166 = some resetZ167 := by decide +kernel
theorem resetR166 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ166.eval e) = some (resetZ167.eval e) := by
  simpa only [resetOp166,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp166 resetH166 e
def resetZ168 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp167 : MAction := .steps 57
theorem resetH167 : resetOp167.exec table resetZ167 = some resetZ168 := by decide +kernel
theorem resetR167 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (resetZ167.eval e) = some (resetZ168.eval e) := by
  simpa only [resetOp167,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp167 resetH167 e
def resetZ169 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp168 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH168 : resetOp168.exec table resetZ168 = some resetZ169 := by decide +kernel
theorem resetR168 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ168.eval e) = some (resetZ169.eval e) := by
  simpa only [resetOp168,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp168 resetH168 e
def resetZ170 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp169 : MAction := .steps 61
theorem resetH169 : resetOp169.exec table resetZ169 = some resetZ170 := by decide +kernel
theorem resetR169 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ169.eval e) = some (resetZ170.eval e) := by
  simpa only [resetOp169,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp169 resetH169 e
def resetZ171 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp170 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 19
theorem resetH170 : resetOp170.exec table resetZ170 = some resetZ171 := by decide +kernel
theorem resetR170 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ170.eval e) = some (resetZ171.eval e) := by
  simpa only [resetOp170,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp170 resetH170 e
def resetZ172 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp171 : MAction := .steps 64
theorem resetH171 : resetOp171.exec table resetZ171 = some resetZ172 := by decide +kernel
theorem resetR171 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ171.eval e) = some (resetZ172.eval e) := by
  simpa only [resetOp171,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp171 resetH171 e
def resetZ173 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100111001110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp172 : MAction := .steps 64
theorem resetH172 : resetOp172.exec table resetZ172 = some resetZ173 := by decide +kernel
theorem resetR172 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ172.eval e) = some (resetZ173.eval e) := by
  simpa only [resetOp172,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp172 resetH172 e
def resetZ174 : MZ := ⟨0,(.periodic (b "1111101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110001110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp173 : MAction := .steps 64
theorem resetH173 : resetOp173.exec table resetZ173 = some resetZ174 := by decide +kernel
theorem resetR173 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ173.eval e) = some (resetZ174.eval e) := by
  simpa only [resetOp173,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp173 resetH173 e
def resetZ175 : MZ := ⟨3,(.periodic (b "01111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1001110011100111001110110011100111001111111110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp174 : MAction := .steps 64
theorem resetH174 : resetOp174.exec table resetZ174 = some resetZ175 := by decide +kernel
theorem resetR174 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ174.eval e) = some (resetZ175.eval e) := by
  simpa only [resetOp174,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp174 resetH174 e

def resetOp175 : MAction := .steps 13
theorem resetH175 : resetOp175.exec table resetZ175 = some resetZ176 := by decide +kernel
theorem resetR175 (e : Nat → Nat) : run0 table (clock 0 0 0 0 13 e) (resetZ175.eval e) = some (resetZ176.eval e) := by
  simpa only [resetOp175,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp175 resetH175 e

theorem resetPart160 (e : Nat → Nat) : run0 table (clock 56 0 0 0 704 e) (resetZ160.eval e) = some (resetZ176.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR160 e) (resetR161 e)) (clockJoin (resetR162 e) (resetR163 e))) (clockJoin (clockJoin (resetR164 e) (resetR165 e)) (clockJoin (resetR166 e) (resetR167 e)))) (clockJoin (clockJoin (clockJoin (resetR168 e) (resetR169 e)) (clockJoin (resetR170 e) (resetR171 e))) (clockJoin (clockJoin (resetR172 e) (resetR173 e)) (clockJoin (resetR174 e) (resetR175 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

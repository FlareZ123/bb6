import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ161 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp160 : MAction := .steps 64
theorem decH160 : decOp160.exec table decZ160 = some decZ161 := by decide +kernel
theorem decR160 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ160.eval e) = some (decZ161.eval e) := by
  simpa only [decOp160,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp160 decH160 e
def decZ162 : MZ := ⟨1,(.periodic (b "1011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp161 : MAction := .steps 64
theorem decH161 : decOp161.exec table decZ161 = some decZ162 := by decide +kernel
theorem decR161 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ161.eval e) = some (decZ162.eval e) := by
  simpa only [decOp161,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp161 decH161 e
def decZ163 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp162 : MAction := .steps 19
theorem decH162 : decOp162.exec table decZ162 = some decZ163 := by decide +kernel
theorem decR162 (e : Nat → Nat) : run0 table (clock 0 0 0 0 19 e) (decZ162.eval e) = some (decZ163.eval e) := by
  simpa only [decOp162,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp162 decH162 e
def decZ164 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp163 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH163 : decOp163.exec table decZ163 = some decZ164 := by decide +kernel
theorem decR163 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ163.eval e) = some (decZ164.eval e) := by
  simpa only [decOp163,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp163 decH163 e
def decZ165 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp164 : MAction := .steps 64
theorem decH164 : decOp164.exec table decZ164 = some decZ165 := by decide +kernel
theorem decR164 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ164.eval e) = some (decZ165.eval e) := by
  simpa only [decOp164,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp164 decH164 e
def decZ166 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp165 : MAction := .steps 9
theorem decH165 : decOp165.exec table decZ165 = some decZ166 := by decide +kernel
theorem decR165 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ165.eval e) = some (decZ166.eval e) := by
  simpa only [decOp165,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp165 decH165 e
def decZ167 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp166 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH166 : decOp166.exec table decZ166 = some decZ167 := by decide +kernel
theorem decR166 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ166.eval e) = some (decZ167.eval e) := by
  simpa only [decOp166,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp166 decH166 e
def decZ168 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp167 : MAction := .steps 64
theorem decH167 : decOp167.exec table decZ167 = some decZ168 := by decide +kernel
theorem decR167 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ167.eval e) = some (decZ168.eval e) := by
  simpa only [decOp167,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp167 decH167 e
def decZ169 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp168 : MAction := .steps 64
theorem decH168 : decOp168.exec table decZ168 = some decZ169 := by decide +kernel
theorem decR168 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ168.eval e) = some (decZ169.eval e) := by
  simpa only [decOp168,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp168 decH168 e
def decZ170 : MZ := ⟨0,(.periodic (b "1101011110101010111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp169 : MAction := .steps 64
theorem decH169 : decOp169.exec table decZ169 = some decZ170 := by decide +kernel
theorem decR169 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ169.eval e) = some (decZ170.eval e) := by
  simpa only [decOp169,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp169 decH169 e
def decZ171 : MZ := ⟨1,(.periodic (b "011110111101111010111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00010001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp170 : MAction := .steps 64
theorem decH170 : decOp170.exec table decZ170 = some decZ171 := by decide +kernel
theorem decR170 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ170.eval e) = some (decZ171.eval e) := by
  simpa only [decOp170,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp170 decH170 e
def decZ172 : MZ := ⟨1,(.periodic (b "111101111011110111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "11100001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp171 : MAction := .steps 64
theorem decH171 : decOp171.exec table decZ171 = some decZ172 := by decide +kernel
theorem decR171 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ171.eval e) = some (decZ172.eval e) := by
  simpa only [decOp171,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp171 decH171 e
def decZ173 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp172 : MAction := .steps 61
theorem decH172 : decOp172.exec table decZ172 = some decZ173 := by decide +kernel
theorem decR172 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ172.eval e) = some (decZ173.eval e) := by
  simpa only [decOp172,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp172 decH172 e
def decZ174 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "0011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp173 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH173 : decOp173.exec table decZ173 = some decZ174 := by decide +kernel
theorem decR173 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ173.eval e) = some (decZ174.eval e) := by
  simpa only [decOp173,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp173 decH173 e
def decZ175 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110000011100111001110011100001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp174 : MAction := .steps 64
theorem decH174 : decOp174.exec table decZ174 = some decZ175 := by decide +kernel
theorem decR174 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ174.eval e) = some (decZ175.eval e) := by
  simpa only [decOp174,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp174 decH174 e

def decOp175 : MAction := .steps 9
theorem decH175 : decOp175.exec table decZ175 = some decZ176 := by decide +kernel
theorem decR175 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ175.eval e) = some (decZ176.eval e) := by
  simpa only [decOp175,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp175 decH175 e

theorem decPart160 (e : Nat → Nat) : run0 table (clock 35 0 0 0 674 e) (decZ160.eval e) = some (decZ176.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR160 e) (decR161 e)) (clockJoin (decR162 e) (decR163 e))) (clockJoin (clockJoin (decR164 e) (decR165 e)) (clockJoin (decR166 e) (decR167 e)))) (clockJoin (clockJoin (clockJoin (decR168 e) (decR169 e)) (clockJoin (decR170 e) (decR171 e))) (clockJoin (clockJoin (decR172 e) (decR173 e)) (clockJoin (decR174 e) (decR175 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

import Raw44Multi601PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ273 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp272 : MAction := .steps 64
theorem decH272 : decOp272.exec table decZ272 = some decZ273 := by decide +kernel
theorem decR272 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ272.eval e) = some (decZ273.eval e) := by
  simpa only [decOp272,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp272 decH272 e
def decZ274 : MZ := ⟨0,(.periodic (b "1101011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp273 : MAction := .steps 64
theorem decH273 : decOp273.exec table decZ273 = some decZ274 := by decide +kernel
theorem decR273 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ273.eval e) = some (decZ274.eval e) := by
  simpa only [decOp273,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp273 decH273 e
def decZ275 : MZ := ⟨2,(.periodic (b "1010111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp274 : MAction := .steps 64
theorem decH274 : decOp274.exec table decZ274 = some decZ275 := by decide +kernel
theorem decR274 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ274.eval e) = some (decZ275.eval e) := by
  simpa only [decOp274,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp274 decH274 e
def decZ276 : MZ := ⟨1,(.periodic (b "11110111111101111111011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp275 : MAction := .steps 64
theorem decH275 : decOp275.exec table decZ275 = some decZ276 := by decide +kernel
theorem decR275 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ275.eval e) = some (decZ276.eval e) := by
  simpa only [decOp275,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp275 decH275 e
def decZ277 : MZ := ⟨1,(.periodic (b "0111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "00001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp276 : MAction := .steps 64
theorem decH276 : decOp276.exec table decZ276 = some decZ277 := by decide +kernel
theorem decR276 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ276.eval e) = some (decZ277.eval e) := by
  simpa only [decOp276,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp276 decH276 e
def decZ278 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp277 : MAction := .steps 23
theorem decH277 : decOp277.exec table decZ277 = some decZ278 := by decide +kernel
theorem decR277 (e : Nat → Nat) : run0 table (clock 0 0 0 0 23 e) (decZ277.eval e) = some (decZ278.eval e) := by
  simpa only [decOp277,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp277 decH277 e
def decZ279 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp278 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011100111001110011100111001110000011100000111001110001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH278 : decOp278.exec table decZ278 = some decZ279 := by decide +kernel
theorem decR278 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ278.eval e) = some (decZ279.eval e) := by
  simpa only [decOp278,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp278 decH278 e

def decOp279 : MAction := .steps 61
theorem decH279 : decOp279.exec table decZ279 = some decZ280 := by decide +kernel
theorem decR279 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ279.eval e) = some (decZ280.eval e) := by
  simpa only [decOp279,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp279 decH279 e

theorem decPart272 (e : Nat → Nat) : run0 table (clock 9 0 0 0 404 e) (decZ272.eval e) = some (decZ280.eval e) :=
  (clockJoin (clockJoin (clockJoin (decR272 e) (decR273 e)) (clockJoin (decR274 e) (decR275 e))) (clockJoin (clockJoin (decR276 e) (decR277 e)) (clockJoin (decR278 e) (decR279 e))))

end BB6Coverage.Agent16.Raw44Multi601Packed

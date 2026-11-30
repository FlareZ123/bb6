import Raw44Multi601PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ65 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp64 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH64 : decOp64.exec table decZ64 = some decZ65 := by decide +kernel
theorem decR64 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ64.eval e) = some (decZ65.eval e) := by
  simpa only [decOp64,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp64 decH64 e
def decZ66 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp65 : MAction := .steps 64
theorem decH65 : decOp65.exec table decZ65 = some decZ66 := by decide +kernel
theorem decR65 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ65.eval e) = some (decZ66.eval e) := by
  simpa only [decOp65,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp65 decH65 e
def decZ67 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp66 : MAction := .steps 1
theorem decH66 : decOp66.exec table decZ66 = some decZ67 := by decide +kernel
theorem decR66 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ66.eval e) = some (decZ67.eval e) := by
  simpa only [decOp66,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp66 decH66 e
def decZ68 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp67 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 21
theorem decH67 : decOp67.exec table decZ67 = some decZ68 := by decide +kernel
theorem decR67 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (decZ67.eval e) = some (decZ68.eval e) := by
  simpa only [decOp67,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp67 decH67 e
def decZ69 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp68 : MAction := .steps 64
theorem decH68 : decOp68.exec table decZ68 = some decZ69 := by decide +kernel
theorem decR68 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ68.eval e) = some (decZ69.eval e) := by
  simpa only [decOp68,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp68 decH68 e
def decZ70 : MZ := ⟨2,(.periodic (b "0111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp69 : MAction := .steps 64
theorem decH69 : decOp69.exec table decZ69 = some decZ70 := by decide +kernel
theorem decR69 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ69.eval e) = some (decZ70.eval e) := by
  simpa only [decOp69,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp69 decH69 e
def decZ71 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp70 : MAction := .steps 57
theorem decH70 : decOp70.exec table decZ70 = some decZ71 := by decide +kernel
theorem decR70 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (decZ70.eval e) = some (decZ71.eval e) := by
  simpa only [decOp70,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp70 decH70 e
def decZ72 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp71 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH71 : decOp71.exec table decZ71 = some decZ72 := by decide +kernel
theorem decR71 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ71.eval e) = some (decZ72.eval e) := by
  simpa only [decOp71,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp71 decH71 e
def decZ73 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp72 : MAction := .steps 64
theorem decH72 : decOp72.exec table decZ72 = some decZ73 := by decide +kernel
theorem decR72 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ72.eval e) = some (decZ73.eval e) := by
  simpa only [decOp72,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp72 decH72 e
def decZ74 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp73 : MAction := .steps 1
theorem decH73 : decOp73.exec table decZ73 = some decZ74 := by decide +kernel
theorem decR73 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ73.eval e) = some (decZ74.eval e) := by
  simpa only [decOp73,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp73 decH73 e
def decZ75 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp74 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 21
theorem decH74 : decOp74.exec table decZ74 = some decZ75 := by decide +kernel
theorem decR74 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (decZ74.eval e) = some (decZ75.eval e) := by
  simpa only [decOp74,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp74 decH74 e
def decZ76 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp75 : MAction := .steps 64
theorem decH75 : decOp75.exec table decZ75 = some decZ76 := by decide +kernel
theorem decR75 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ75.eval e) = some (decZ76.eval e) := by
  simpa only [decOp75,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp75 decH75 e
def decZ77 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100011100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp76 : MAction := .steps 64
theorem decH76 : decOp76.exec table decZ76 = some decZ77 := by decide +kernel
theorem decR76 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ76.eval e) = some (decZ77.eval e) := by
  simpa only [decOp76,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp76 decH76 e
def decZ78 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011101100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp77 : MAction := .steps 37
theorem decH77 : decOp77.exec table decZ77 = some decZ78 := by decide +kernel
theorem decR77 (e : Nat → Nat) : run0 table (clock 0 0 0 0 37 e) (decZ77.eval e) = some (decZ78.eval e) := by
  simpa only [decOp77,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp77 decH77 e
def decZ79 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "1110011101100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp78 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "1110011101100111001111110111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH78 : decOp78.exec table decZ78 = some decZ79 := by decide +kernel
theorem decR78 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ78.eval e) = some (decZ79.eval e) := by
  simpa only [decOp78,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp78 decH78 e

def decOp79 : MAction := .steps 64
theorem decH79 : decOp79.exec table decZ79 = some decZ80 := by decide +kernel
theorem decR79 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ79.eval e) = some (decZ80.eval e) := by
  simpa only [decOp79,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp79 decH79 e

theorem decPart64 (e : Nat → Nat) : run0 table (clock 69 0 0 0 544 e) (decZ64.eval e) = some (decZ80.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR64 e) (decR65 e)) (clockJoin (decR66 e) (decR67 e))) (clockJoin (clockJoin (decR68 e) (decR69 e)) (clockJoin (decR70 e) (decR71 e)))) (clockJoin (clockJoin (clockJoin (decR72 e) (decR73 e)) (clockJoin (decR74 e) (decR75 e))) (clockJoin (clockJoin (decR76 e) (decR77 e)) (clockJoin (decR78 e) (decR79 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

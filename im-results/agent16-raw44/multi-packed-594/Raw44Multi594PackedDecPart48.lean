import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ49 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp48 : MAction := .steps 26
theorem decH48 : decOp48.exec table decZ48 = some decZ49 := by decide +kernel
theorem decR48 (e : Nat → Nat) : run0 table (clock 0 0 0 0 26 e) (decZ48.eval e) = some (decZ49.eval e) := by
  simpa only [decOp48,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp48 decH48 e
def decZ50 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp49 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH49 : decOp49.exec table decZ49 = some decZ50 := by decide +kernel
theorem decR49 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ49.eval e) = some (decZ50.eval e) := by
  simpa only [decOp49,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp49 decH49 e
def decZ51 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp50 : MAction := .steps 61
theorem decH50 : decOp50.exec table decZ50 = some decZ51 := by decide +kernel
theorem decR50 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ50.eval e) = some (decZ51.eval e) := by
  simpa only [decOp50,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp50 decH50 e
def decZ52 : MZ := ⟨4,(.periodic (b "1") (b "11110") 0 (.lit (b "11"))),(.periodic (b "111100111001110011100111001110001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp51 : MAction := .right (b "1") (b "11110011100111001110011100111") (b "00111") (b "11110") (.lit (b "11")) (.periodic (b "0001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH51 : decOp51.exec table decZ51 = some decZ52 := by decide +kernel
theorem decR51 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ51.eval e) = some (decZ52.eval e) := by
  simpa only [decOp51,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp51 decH51 e
def decZ53 : MZ := ⟨2,(.periodic (b "0110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "111111001110001110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp52 : MAction := .steps 64
theorem decH52 : decOp52.exec table decZ52 = some decZ53 := by decide +kernel
theorem decR52 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ52.eval e) = some (decZ53.eval e) := by
  simpa only [decOp52,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp52 decH52 e
def decZ54 : MZ := ⟨1,(.periodic (b "11101111011110111101111011110") (b "11110") 0 (.lit (b "11"))),(.periodic (b "01110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp53 : MAction := .steps 50
theorem decH53 : decOp53.exec table decZ53 = some decZ54 := by decide +kernel
theorem decR53 (e : Nat → Nat) : run0 table (clock 0 0 0 0 50 e) (decZ53.eval e) = some (decZ54.eval e) := by
  simpa only [decOp53,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp53 decH53 e
def decZ55 : MZ := ⟨1,(.lit (b "1110111101111011110111101111011")),(.periodic (b "") (b "01110") 0 (.periodic (b "01110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp54 : MAction := .left (b "11101111011110111101111011110") (b "") (b "11110") (b "01110") (.lit (b "11")) (.periodic (b "01110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH54 : decOp54.exec table decZ54 = some decZ55 := by decide +kernel
theorem decR54 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ54.eval e) = some (decZ55.eval e) := by
  simpa only [decOp54,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp54 decH54 e
def decZ56 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "11100111001110011100111001110") (b "01110") 0 (.periodic (b "01110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp55 : MAction := .steps 63
theorem decH55 : decOp55.exec table decZ55 = some decZ56 := by decide +kernel
theorem decR55 (e : Nat → Nat) : run0 table (clock 0 0 0 0 63 e) (decZ55.eval e) = some (decZ56.eval e) := by
  simpa only [decOp55,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp55 decH55 e
def decZ57 : MZ := ⟨5,(.periodic (b "1") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111001110011100111001110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp56 : MAction := .right (b "1") (b "11100111001110011100111001110") (b "01110") (b "01111") (.lit (b "011")) (.periodic (b "01110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH56 : decOp56.exec table decZ56 = some decZ57 := by decide +kernel
theorem decR56 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ56.eval e) = some (decZ57.eval e) := by
  simpa only [decOp56,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp56 decH56 e
def decZ58 : MZ := ⟨3,(.periodic (b "1011011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1111100111001110110011100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp57 : MAction := .steps 64
theorem decH57 : decOp57.exec table decZ57 = some decZ58 := by decide +kernel
theorem decR57 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ57.eval e) = some (decZ58.eval e) := by
  simpa only [decOp57,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp57 decH57 e
def decZ59 : MZ := ⟨1,(.periodic (b "1011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011111100111001111111110001110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp58 : MAction := .steps 64
theorem decH58 : decOp58.exec table decZ58 = some decZ59 := by decide +kernel
theorem decR58 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ58.eval e) = some (decZ59.eval e) := by
  simpa only [decOp58,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp58 decH58 e
def decZ60 : MZ := ⟨2,(.periodic (b "011010101011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11101110011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp59 : MAction := .steps 64
theorem decH59 : decOp59.exec table decZ59 = some decZ60 := by decide +kernel
theorem decR59 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ59.eval e) = some (decZ60.eval e) := by
  simpa only [decOp59,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp59 decH59 e
def decZ61 : MZ := ⟨1,(.periodic (b "1011110111101111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1110011100111010011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp60 : MAction := .steps 64
theorem decH60 : decOp60.exec table decZ60 = some decZ61 := by decide +kernel
theorem decR60 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ60.eval e) = some (decZ61.eval e) := by
  simpa only [decOp60,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp60 decH60 e
def decZ62 : MZ := ⟨3,(.periodic (b "011111011111110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "10011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp61 : MAction := .steps 64
theorem decH61 : decOp61.exec table decZ61 = some decZ62 := by decide +kernel
theorem decR61 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ61.eval e) = some (decZ62.eval e) := by
  simpa only [decOp61,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp61 decH61 e
def decZ63 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp62 : MAction := .steps 14
theorem decH62 : decOp62.exec table decZ62 = some decZ63 := by decide +kernel
theorem decR62 (e : Nat → Nat) : run0 table (clock 0 0 0 0 14 e) (decZ62.eval e) = some (decZ63.eval e) := by
  simpa only [decOp62,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp62 decH62 e

def decOp63 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "000111001110011100000111001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH63 : decOp63.exec table decZ63 = some decZ64 := by decide +kernel
theorem decR63 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ63.eval e) = some (decZ64.eval e) := by
  simpa only [decOp63,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp63 decH63 e

theorem decPart48 (e : Nat → Nat) : run0 table (clock 61 0 0 0 598 e) (decZ48.eval e) = some (decZ64.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR48 e) (decR49 e)) (clockJoin (decR50 e) (decR51 e))) (clockJoin (clockJoin (decR52 e) (decR53 e)) (clockJoin (decR54 e) (decR55 e)))) (clockJoin (clockJoin (clockJoin (decR56 e) (decR57 e)) (clockJoin (decR58 e) (decR59 e))) (clockJoin (clockJoin (decR60 e) (decR61 e)) (clockJoin (decR62 e) (decR63 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

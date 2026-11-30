import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ97 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp96 : MAction := .steps 57
theorem decH96 : decOp96.exec table decZ96 = some decZ97 := by decide +kernel
theorem decR96 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (decZ96.eval e) = some (decZ97.eval e) := by
  simpa only [decOp96,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp96 decH96 e
def decZ98 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp97 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH97 : decOp97.exec table decZ97 = some decZ98 := by decide +kernel
theorem decR97 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ97.eval e) = some (decZ98.eval e) := by
  simpa only [decOp97,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp97 decH97 e
def decZ99 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp98 : MAction := .steps 61
theorem decH98 : decOp98.exec table decZ98 = some decZ99 := by decide +kernel
theorem decR98 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ98.eval e) = some (decZ99.eval e) := by
  simpa only [decOp98,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp98 decH98 e
def decZ100 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp99 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH99 : decOp99.exec table decZ99 = some decZ100 := by decide +kernel
theorem decR99 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ99.eval e) = some (decZ100.eval e) := by
  simpa only [decOp99,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp99 decH99 e
def decZ101 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp100 : MAction := .steps 64
theorem decH100 : decOp100.exec table decZ100 = some decZ101 := by decide +kernel
theorem decR100 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ100.eval e) = some (decZ101.eval e) := by
  simpa only [decOp100,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp100 decH100 e
def decZ102 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111011001111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp101 : MAction := .steps 64
theorem decH101 : decOp101.exec table decZ101 = some decZ102 := by decide +kernel
theorem decR101 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ101.eval e) = some (decZ102.eval e) := by
  simpa only [decOp101,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp101 decH101 e
def decZ103 : MZ := ⟨5,(.periodic (b "1011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001111111110111001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp102 : MAction := .steps 64
theorem decH102 : decOp102.exec table decZ102 = some decZ103 := by decide +kernel
theorem decR102 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ102.eval e) = some (decZ103.eval e) := by
  simpa only [decOp102,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp102 decH102 e
def decZ104 : MZ := ⟨4,(.periodic (b "1111101111111011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "101001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp103 : MAction := .steps 64
theorem decH103 : decOp103.exec table decZ103 = some decZ104 := by decide +kernel
theorem decR103 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ103.eval e) = some (decZ104.eval e) := by
  simpa only [decOp103,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp103 decH103 e
def decZ105 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp104 : MAction := .steps 57
theorem decH104 : decOp104.exec table decZ104 = some decZ105 := by decide +kernel
theorem decR104 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (decZ104.eval e) = some (decZ105.eval e) := by
  simpa only [decOp104,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp104 decH104 e
def decZ106 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp105 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH105 : decOp105.exec table decZ105 = some decZ106 := by decide +kernel
theorem decR105 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ105.eval e) = some (decZ106.eval e) := by
  simpa only [decOp105,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp105 decH105 e
def decZ107 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp106 : MAction := .steps 61
theorem decH106 : decOp106.exec table decZ106 = some decZ107 := by decide +kernel
theorem decR106 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ106.eval e) = some (decZ107.eval e) := by
  simpa only [decOp106,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp106 decH106 e
def decZ108 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp107 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH107 : decOp107.exec table decZ107 = some decZ108 := by decide +kernel
theorem decR107 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ107.eval e) = some (decZ108.eval e) := by
  simpa only [decOp107,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp107 decH107 e
def decZ109 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01110011100111001110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp108 : MAction := .steps 64
theorem decH108 : decOp108.exec table decZ108 = some decZ109 := by decide +kernel
theorem decR108 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ108.eval e) = some (decZ109.eval e) := by
  simpa only [decOp108,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp108 decH108 e
def decZ110 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110000011100000111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp109 : MAction := .steps 64
theorem decH109 : decOp109.exec table decZ109 = some decZ110 := by decide +kernel
theorem decR109 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ109.eval e) = some (decZ110.eval e) := by
  simpa only [decOp109,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp109 decH109 e
def decZ111 : MZ := ⟨1,(.periodic (b "10111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp110 : MAction := .steps 64
theorem decH110 : decOp110.exec table decZ110 = some decZ111 := by decide +kernel
theorem decR110 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ110.eval e) = some (decZ111.eval e) := by
  simpa only [decOp110,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp110 decH110 e

def decOp111 : MAction := .steps 17
theorem decH111 : decOp111.exec table decZ111 = some decZ112 := by decide +kernel
theorem decR111 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (decZ111.eval e) = some (decZ112.eval e) := by
  simpa only [decOp111,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp111 decH111 e

theorem decPart96 (e : Nat → Nat) : run0 table (clock 56 0 0 0 701 e) (decZ96.eval e) = some (decZ112.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR96 e) (decR97 e)) (clockJoin (decR98 e) (decR99 e))) (clockJoin (clockJoin (decR100 e) (decR101 e)) (clockJoin (decR102 e) (decR103 e)))) (clockJoin (clockJoin (clockJoin (decR104 e) (decR105 e)) (clockJoin (decR106 e) (decR107 e))) (clockJoin (clockJoin (decR108 e) (decR109 e)) (clockJoin (decR110 e) (decR111 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

import Raw44Multi647PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ113 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp112 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH112 : decOp112.exec table decZ112 = some decZ113 := by decide +kernel
theorem decR112 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ112.eval e) = some (decZ113.eval e) := by
  simpa only [decOp112,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp112 decH112 e
def decZ114 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp113 : MAction := .steps 61
theorem decH113 : decOp113.exec table decZ113 = some decZ114 := by decide +kernel
theorem decR113 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ113.eval e) = some (decZ114.eval e) := by
  simpa only [decOp113,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp113 decH113 e
def decZ115 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp114 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH114 : decOp114.exec table decZ114 = some decZ115 := by decide +kernel
theorem decR114 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ114.eval e) = some (decZ115.eval e) := by
  simpa only [decOp114,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp114 decH114 e
def decZ116 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp115 : MAction := .steps 64
theorem decH115 : decOp115.exec table decZ115 = some decZ116 := by decide +kernel
theorem decR115 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ115.eval e) = some (decZ116.eval e) := by
  simpa only [decOp115,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp115 decH115 e
def decZ117 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110001111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp116 : MAction := .steps 64
theorem decH116 : decOp116.exec table decZ116 = some decZ117 := by decide +kernel
theorem decR116 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ116.eval e) = some (decZ117.eval e) := by
  simpa only [decOp116,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp116 decH116 e
def decZ118 : MZ := ⟨3,(.periodic (b "111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp117 : MAction := .steps 64
theorem decH117 : decOp117.exec table decZ117 = some decZ118 := by decide +kernel
theorem decR117 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ117.eval e) = some (decZ118.eval e) := by
  simpa only [decOp117,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp117 decH117 e
def decZ119 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp118 : MAction := .steps 21
theorem decH118 : decOp118.exec table decZ118 = some decZ119 := by decide +kernel
theorem decR118 (e : Nat → Nat) : run0 table (clock 0 0 0 0 21 e) (decZ118.eval e) = some (decZ119.eval e) := by
  simpa only [decOp118,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp118 decH118 e
def decZ120 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp119 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH119 : decOp119.exec table decZ119 = some decZ120 := by decide +kernel
theorem decR119 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ119.eval e) = some (decZ120.eval e) := by
  simpa only [decOp119,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp119 decH119 e
def decZ121 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp120 : MAction := .steps 61
theorem decH120 : decOp120.exec table decZ120 = some decZ121 := by decide +kernel
theorem decR120 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (decZ120.eval e) = some (decZ121.eval e) := by
  simpa only [decOp120,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp120 decH120 e
def decZ122 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp121 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 19
theorem decH121 : decOp121.exec table decZ121 = some decZ122 := by decide +kernel
theorem decR121 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (decZ121.eval e) = some (decZ122.eval e) := by
  simpa only [decOp121,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp121 decH121 e
def decZ123 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp122 : MAction := .steps 64
theorem decH122 : decOp122.exec table decZ122 = some decZ123 := by decide +kernel
theorem decR122 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ122.eval e) = some (decZ123.eval e) := by
  simpa only [decOp122,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp122 decH122 e
def decZ124 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100111001110111110111001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp123 : MAction := .steps 64
theorem decH123 : decOp123.exec table decZ123 = some decZ124 := by decide +kernel
theorem decR123 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ123.eval e) = some (decZ124.eval e) := by
  simpa only [decOp123,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp123 decH123 e
def decZ125 : MZ := ⟨1,(.periodic (b "1101011110101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp124 : MAction := .steps 64
theorem decH124 : decOp124.exec table decZ124 = some decZ125 := by decide +kernel
theorem decR124 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ124.eval e) = some (decZ125.eval e) := by
  simpa only [decOp124,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp124 decH124 e
def decZ126 : MZ := ⟨1,(.periodic (b "1111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp125 : MAction := .steps 64
theorem decH125 : decOp125.exec table decZ125 = some decZ126 := by decide +kernel
theorem decR125 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ125.eval e) = some (decZ126.eval e) := by
  simpa only [decOp125,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp125 decH125 e
def decZ127 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp126 : MAction := .steps 29
theorem decH126 : decOp126.exec table decZ126 = some decZ127 := by decide +kernel
theorem decR126 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (decZ126.eval e) = some (decZ127.eval e) := by
  simpa only [decOp126,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp126 decH126 e

def decOp127 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100000111111011101001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "111") (b "00111") 2 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH127 : decOp127.exec table decZ127 = some decZ128 := by decide +kernel
theorem decR127 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ127.eval e) = some (decZ128.eval e) := by
  simpa only [decOp127,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp127 decH127 e

theorem decPart112 (e : Nat → Nat) : run0 table (clock 65 0 0 0 620 e) (decZ112.eval e) = some (decZ128.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR112 e) (decR113 e)) (clockJoin (decR114 e) (decR115 e))) (clockJoin (clockJoin (decR116 e) (decR117 e)) (clockJoin (decR118 e) (decR119 e)))) (clockJoin (clockJoin (clockJoin (decR120 e) (decR121 e)) (clockJoin (decR122 e) (decR123 e))) (clockJoin (clockJoin (decR124 e) (decR125 e)) (clockJoin (decR126 e) (decR127 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

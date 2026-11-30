import Raw44Multi647PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ113 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "01111110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp112 : MAction := .steps 64
theorem resetH112 : resetOp112.exec table resetZ112 = some resetZ113 := by decide +kernel
theorem resetR112 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ112.eval e) = some (resetZ113.eval e) := by
  simpa only [resetOp112,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp112 resetH112 e
def resetZ114 : MZ := ⟨3,(.periodic (b "111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp113 : MAction := .steps 64
theorem resetH113 : resetOp113.exec table resetZ113 = some resetZ114 := by decide +kernel
theorem resetR113 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ113.eval e) = some (resetZ114.eval e) := by
  simpa only [resetOp113,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp113 resetH113 e
def resetZ115 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp114 : MAction := .steps 21
theorem resetH114 : resetOp114.exec table resetZ114 = some resetZ115 := by decide +kernel
theorem resetR114 (e : Nat → Nat) : run0 table (clock 0 0 0 0 21 e) (resetZ114.eval e) = some (resetZ115.eval e) := by
  simpa only [resetOp114,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp114 resetH114 e
def resetZ116 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "0011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp115 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "0011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH115 : resetOp115.exec table resetZ115 = some resetZ116 := by decide +kernel
theorem resetR115 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ115.eval e) = some (resetZ116.eval e) := by
  simpa only [resetOp115,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp115 resetH115 e
def resetZ117 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "0011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp116 : MAction := .steps 61
theorem resetH116 : resetOp116.exec table resetZ116 = some resetZ117 := by decide +kernel
theorem resetR116 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ116.eval e) = some (resetZ117.eval e) := by
  simpa only [resetOp116,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp116 resetH116 e
def resetZ118 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "111100111001110011100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp117 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "0011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH117 : resetOp117.exec table resetZ117 = some resetZ118 := by decide +kernel
theorem resetR117 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ117.eval e) = some (resetZ118.eval e) := by
  simpa only [resetOp117,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp117 resetH117 e
def resetZ119 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp118 : MAction := .steps 64
theorem resetH118 : resetOp118.exec table resetZ118 = some resetZ119 := by decide +kernel
theorem resetR118 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ118.eval e) = some (resetZ119.eval e) := by
  simpa only [resetOp118,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp118 resetH118 e
def resetZ120 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp119 : MAction := .steps 64
theorem resetH119 : resetOp119.exec table resetZ119 = some resetZ120 := by decide +kernel
theorem resetR119 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ119.eval e) = some (resetZ120.eval e) := by
  simpa only [resetOp119,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp119 resetH119 e
def resetZ121 : MZ := ⟨1,(.periodic (b "1101011110101111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp120 : MAction := .steps 64
theorem resetH120 : resetOp120.exec table resetZ120 = some resetZ121 := by decide +kernel
theorem resetR120 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ120.eval e) = some (resetZ121.eval e) := by
  simpa only [resetOp120,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp120 resetH120 e
def resetZ122 : MZ := ⟨1,(.periodic (b "1111011110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp121 : MAction := .steps 64
theorem resetH121 : resetOp121.exec table resetZ121 = some resetZ122 := by decide +kernel
theorem resetR121 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ121.eval e) = some (resetZ122.eval e) := by
  simpa only [resetOp121,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp121 resetH121 e
def resetZ123 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp122 : MAction := .steps 29
theorem resetH122 : resetOp122.exec table resetZ122 = some resetZ123 := by decide +kernel
theorem resetR122 (e : Nat → Nat) : run0 table (clock 0 0 0 0 29 e) (resetZ122.eval e) = some (resetZ123.eval e) := by
  simpa only [resetOp122,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp122 resetH122 e
def resetZ124 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp123 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem resetH123 : resetOp123.exec table resetZ123 = some resetZ124 := by decide +kernel
theorem resetR123 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ123.eval e) = some (resetZ124.eval e) := by
  simpa only [resetOp123,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp123 resetH123 e
def resetZ125 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def resetOp124 : MAction := .steps 61
theorem resetH124 : resetOp124.exec table resetZ124 = some resetZ125 := by decide +kernel
theorem resetR124 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (resetZ124.eval e) = some (resetZ125.eval e) := by
  simpa only [resetOp124,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp124 resetH124 e
def resetZ126 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp125 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem resetH125 : resetOp125.exec table resetZ125 = some resetZ126 := by decide +kernel
theorem resetR125 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (resetZ125.eval e) = some (resetZ126.eval e) := by
  simpa only [resetOp125,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp125 resetH125 e
def resetZ127 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "1110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def resetOp126 : MAction := .steps 64
theorem resetH126 : resetOp126.exec table resetZ126 = some resetZ127 := by decide +kernel
theorem resetR126 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ126.eval e) = some (resetZ127.eval e) := by
  simpa only [resetOp126,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp126 resetH126 e

def resetOp127 : MAction := .steps 64
theorem resetH127 : resetOp127.exec table resetZ127 = some resetZ128 := by decide +kernel
theorem resetR127 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ127.eval e) = some (resetZ128.eval e) := by
  simpa only [resetOp127,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp127 resetH127 e

theorem resetPart112 (e : Nat → Nat) : run0 table (clock 56 0 0 0 684 e) (resetZ112.eval e) = some (resetZ128.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR112 e) (resetR113 e)) (clockJoin (resetR114 e) (resetR115 e))) (clockJoin (clockJoin (resetR116 e) (resetR117 e)) (clockJoin (resetR118 e) (resetR119 e)))) (clockJoin (clockJoin (clockJoin (resetR120 e) (resetR121 e)) (clockJoin (resetR122 e) (resetR123 e))) (clockJoin (clockJoin (resetR124 e) (resetR125 e)) (clockJoin (resetR126 e) (resetR127 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

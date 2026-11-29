import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ113 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp112 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH112 : zeroOp112.exec table zeroZ112 = some zeroZ113 := by decide +kernel
theorem zeroR112 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ112.eval e) = some (zeroZ113.eval e) := by
  simpa only [zeroOp112,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp112 zeroH112 e
def zeroZ114 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp113 : MAction := .steps 64
theorem zeroH113 : zeroOp113.exec table zeroZ113 = some zeroZ114 := by decide +kernel
theorem zeroR113 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ113.eval e) = some (zeroZ114.eval e) := by
  simpa only [zeroOp113,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp113 zeroH113 e
def zeroZ115 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp114 : MAction := .steps 9
theorem zeroH114 : zeroOp114.exec table zeroZ114 = some zeroZ115 := by decide +kernel
theorem zeroR114 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ114.eval e) = some (zeroZ115.eval e) := by
  simpa only [zeroOp114,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp114 zeroH114 e
def zeroZ116 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp115 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH115 : zeroOp115.exec table zeroZ115 = some zeroZ116 := by decide +kernel
theorem zeroR115 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ115.eval e) = some (zeroZ116.eval e) := by
  simpa only [zeroOp115,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp115 zeroH115 e
def zeroZ117 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp116 : MAction := .steps 64
theorem zeroH116 : zeroOp116.exec table zeroZ116 = some zeroZ117 := by decide +kernel
theorem zeroR116 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ116.eval e) = some (zeroZ117.eval e) := by
  simpa only [zeroOp116,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp116 zeroH116 e
def zeroZ118 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp117 : MAction := .steps 64
theorem zeroH117 : zeroOp117.exec table zeroZ117 = some zeroZ118 := by decide +kernel
theorem zeroR117 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ117.eval e) = some (zeroZ118.eval e) := by
  simpa only [zeroOp117,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp117 zeroH117 e
def zeroZ119 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp118 : MAction := .steps 53
theorem zeroH118 : zeroOp118.exec table zeroZ118 = some zeroZ119 := by decide +kernel
theorem zeroR118 (e : Nat → Nat) : run0 table (clock 0 0 0 0 53 e) (zeroZ118.eval e) = some (zeroZ119.eval e) := by
  simpa only [zeroOp118,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp118 zeroH118 e
def zeroZ120 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp119 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH119 : zeroOp119.exec table zeroZ119 = some zeroZ120 := by decide +kernel
theorem zeroR119 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ119.eval e) = some (zeroZ120.eval e) := by
  simpa only [zeroOp119,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp119 zeroH119 e
def zeroZ121 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp120 : MAction := .steps 64
theorem zeroH120 : zeroOp120.exec table zeroZ120 = some zeroZ121 := by decide +kernel
theorem zeroR120 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ120.eval e) = some (zeroZ121.eval e) := by
  simpa only [zeroOp120,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp120 zeroH120 e
def zeroZ122 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp121 : MAction := .steps 9
theorem zeroH121 : zeroOp121.exec table zeroZ121 = some zeroZ122 := by decide +kernel
theorem zeroR121 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ121.eval e) = some (zeroZ122.eval e) := by
  simpa only [zeroOp121,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp121 zeroH121 e
def zeroZ123 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp122 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH122 : zeroOp122.exec table zeroZ122 = some zeroZ123 := by decide +kernel
theorem zeroR122 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ122.eval e) = some (zeroZ123.eval e) := by
  simpa only [zeroOp122,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp122 zeroH122 e
def zeroZ124 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp123 : MAction := .steps 64
theorem zeroH123 : zeroOp123.exec table zeroZ123 = some zeroZ124 := by decide +kernel
theorem zeroR123 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ123.eval e) = some (zeroZ124.eval e) := by
  simpa only [zeroOp123,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp123 zeroH123 e
def zeroZ125 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011101111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp124 : MAction := .steps 64
theorem zeroH124 : zeroOp124.exec table zeroZ124 = some zeroZ125 := by decide +kernel
theorem zeroR124 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ124.eval e) = some (zeroZ125.eval e) := by
  simpa only [zeroOp124,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp124 zeroH124 e
def zeroZ126 : MZ := ⟨1,(.periodic (b "11110101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp125 : MAction := .steps 64
theorem zeroH125 : zeroOp125.exec table zeroZ125 = some zeroZ126 := by decide +kernel
theorem zeroR125 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ125.eval e) = some (zeroZ126.eval e) := by
  simpa only [zeroOp125,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp125 zeroH125 e
def zeroZ127 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp126 : MAction := .steps 55
theorem zeroH126 : zeroOp126.exec table zeroZ126 = some zeroZ127 := by decide +kernel
theorem zeroR126 (e : Nat → Nat) : run0 table (clock 0 0 0 0 55 e) (zeroZ126.eval e) = some (zeroZ127.eval e) := by
  simpa only [zeroOp126,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp126 zeroH126 e

def zeroOp127 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111000001111110111010011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH127 : zeroOp127.exec table zeroZ127 = some zeroZ128 := by decide +kernel
theorem zeroR127 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ127.eval e) = some (zeroZ128.eval e) := by
  simpa only [zeroOp127,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp127 zeroH127 e

theorem zeroPart112 (e : Nat → Nat) : run0 table (clock 61 0 0 0 574 e) (zeroZ112.eval e) = some (zeroZ128.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR112 e) (zeroR113 e)) (clockJoin (zeroR114 e) (zeroR115 e))) (clockJoin (clockJoin (zeroR116 e) (zeroR117 e)) (clockJoin (zeroR118 e) (zeroR119 e)))) (clockJoin (clockJoin (clockJoin (zeroR120 e) (zeroR121 e)) (clockJoin (zeroR122 e) (zeroR123 e))) (clockJoin (clockJoin (zeroR124 e) (zeroR125 e)) (clockJoin (zeroR126 e) (zeroR127 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

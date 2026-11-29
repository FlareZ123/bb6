import Raw44Multi594PackedResetBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def resetZ145 : MZ := ⟨1,(.periodic (b "1111011111011111011110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp144 : MAction := .left (b "1111011111011111011") (b "") (b "111011") (b "011100") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))) (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))) 1 10
theorem resetH144 : resetOp144.exec table resetZ144 = some resetZ145 := by decide +kernel
theorem resetR144 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (resetZ144.eval e) = some (resetZ145.eval e) := by
  simpa only [resetOp144,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp144 resetH144 e
def resetZ146 : MZ := ⟨2,(.periodic (b "01111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp145 : MAction := .steps 64
theorem resetH145 : resetOp145.exec table resetZ145 = some resetZ146 := by decide +kernel
theorem resetR145 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ145.eval e) = some (resetZ146.eval e) := by
  simpa only [resetOp145,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp145 resetH145 e
def resetZ147 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp146 : MAction := .steps 48
theorem resetH146 : resetOp146.exec table resetZ146 = some resetZ147 := by decide +kernel
theorem resetR146 (e : Nat → Nat) : run0 table (clock 0 0 0 0 48 e) (resetZ146.eval e) = some (resetZ147.eval e) := by
  simpa only [resetOp146,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp146 resetH146 e
def resetZ148 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp147 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH147 : resetOp147.exec table resetZ147 = some resetZ148 := by decide +kernel
theorem resetR147 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ147.eval e) = some (resetZ148.eval e) := by
  simpa only [resetOp147,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp147 resetH147 e
def resetZ149 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp148 : MAction := .steps 64
theorem resetH148 : resetOp148.exec table resetZ148 = some resetZ149 := by decide +kernel
theorem resetR148 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ148.eval e) = some (resetZ149.eval e) := by
  simpa only [resetOp148,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp148 resetH148 e
def resetZ150 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp149 : MAction := .steps 9
theorem resetH149 : resetOp149.exec table resetZ149 = some resetZ150 := by decide +kernel
theorem resetR149 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ149.eval e) = some (resetZ150.eval e) := by
  simpa only [resetOp149,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp149 resetH149 e
def resetZ151 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp150 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 17
theorem resetH150 : resetOp150.exec table resetZ150 = some resetZ151 := by decide +kernel
theorem resetR150 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ150.eval e) = some (resetZ151.eval e) := by
  simpa only [resetOp150,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp150 resetH150 e
def resetZ152 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp151 : MAction := .steps 64
theorem resetH151 : resetOp151.exec table resetZ151 = some resetZ152 := by decide +kernel
theorem resetR151 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ151.eval e) = some (resetZ152.eval e) := by
  simpa only [resetOp151,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp151 resetH151 e
def resetZ153 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp152 : MAction := .steps 64
theorem resetH152 : resetOp152.exec table resetZ152 = some resetZ153 := by decide +kernel
theorem resetR152 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ152.eval e) = some (resetZ153.eval e) := by
  simpa only [resetOp152,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp152 resetH152 e
def resetZ154 : MZ := ⟨1,(.periodic (b "1011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp153 : MAction := .steps 64
theorem resetH153 : resetOp153.exec table resetZ153 = some resetZ154 := by decide +kernel
theorem resetR153 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ153.eval e) = some (resetZ154.eval e) := by
  simpa only [resetOp153,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp153 resetH153 e
def resetZ155 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp154 : MAction := .steps 19
theorem resetH154 : resetOp154.exec table resetZ154 = some resetZ155 := by decide +kernel
theorem resetR154 (e : Nat → Nat) : run0 table (clock 0 0 0 0 19 e) (resetZ154.eval e) = some (resetZ155.eval e) := by
  simpa only [resetOp154,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp154 resetH154 e
def resetZ156 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp155 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 9
theorem resetH155 : resetOp155.exec table resetZ155 = some resetZ156 := by decide +kernel
theorem resetR155 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (resetZ155.eval e) = some (resetZ156.eval e) := by
  simpa only [resetOp155,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp155 resetH155 e
def resetZ157 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp156 : MAction := .steps 64
theorem resetH156 : resetOp156.exec table resetZ156 = some resetZ157 := by decide +kernel
theorem resetR156 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ156.eval e) = some (resetZ157.eval e) := by
  simpa only [resetOp156,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp156 resetH156 e
def resetZ158 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))))⟩

def resetOp157 : MAction := .steps 9
theorem resetH157 : resetOp157.exec table resetZ157 = some resetZ158 := by decide +kernel
theorem resetR157 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (resetZ157.eval e) = some (resetZ158.eval e) := by
  simpa only [resetOp157,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp157 resetH157 e
def resetZ159 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111"))))⟩

def resetOp158 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100111111111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "11100") (b "11100") 3 (.lit (b "000111001110011100111111")))) 0 17
theorem resetH158 : resetOp158.exec table resetZ158 = some resetZ159 := by decide +kernel
theorem resetR158 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (resetZ158.eval e) = some (resetZ159.eval e) := by
  simpa only [resetOp158,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp158 resetH158 e

def resetOp159 : MAction := .steps 64
theorem resetH159 : resetOp159.exec table resetZ159 = some resetZ160 := by decide +kernel
theorem resetR159 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (resetZ159.eval e) = some (resetZ160.eval e) := by
  simpa only [resetOp159,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table resetOp159 resetH159 e

theorem resetPart144 (e : Nat → Nat) : run0 table (clock 52 10 0 0 533 e) (resetZ144.eval e) = some (resetZ160.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (resetR144 e) (resetR145 e)) (clockJoin (resetR146 e) (resetR147 e))) (clockJoin (clockJoin (resetR148 e) (resetR149 e)) (clockJoin (resetR150 e) (resetR151 e)))) (clockJoin (clockJoin (clockJoin (resetR152 e) (resetR153 e)) (clockJoin (resetR154 e) (resetR155 e))) (clockJoin (clockJoin (resetR156 e) (resetR157 e)) (clockJoin (resetR158 e) (resetR159 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

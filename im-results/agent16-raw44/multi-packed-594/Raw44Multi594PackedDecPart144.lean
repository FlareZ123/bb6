import Raw44Multi594PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ145 : MZ := ⟨1,(.periodic (b "110111101111011") (b "11011") 3 (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011")))))),(.lit (b "111"))⟩

def decOp144 : MAction := .steps 32
theorem decH144 : decOp144.exec table decZ144 = some decZ145 := by decide +kernel
theorem decR144 (e : Nat → Nat) : run0 table (clock 0 0 0 0 32 e) (decZ144.eval e) = some (decZ145.eval e) := by
  simpa only [decOp144,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp144 decH144 e
def decZ146 : MZ := ⟨1,(.periodic (b "110111101111011110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))),(.periodic (b "") (b "00111") 3 (.lit (b "111")))⟩

def decOp145 : MAction := .left (b "110111101111011") (b "") (b "11011") (b "00111") (.periodic (b "110101111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))) (.lit (b "111")) 3 9
theorem decH145 : decOp145.exec table decZ145 = some decZ146 := by decide +kernel
theorem decR145 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (decZ145.eval e) = some (decZ146.eval e) := by
  simpa only [decOp145,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp145 decH145 e
def decZ147 : MZ := ⟨1,(.periodic (b "011111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))),(.periodic (b "111001110011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp146 : MAction := .steps 38
theorem decH146 : decOp146.exec table decZ146 = some decZ147 := by decide +kernel
theorem decR146 (e : Nat → Nat) : run0 table (clock 0 0 0 0 38 e) (decZ146.eval e) = some (decZ147.eval e) := by
  simpa only [decOp146,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp146 decH146 e
def decZ148 : MZ := ⟨1,(.periodic (b "0") (b "11011") 3 (.periodic (b "11111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011")))))),(.lit (b "111001110011100111111"))⟩

def decOp147 : MAction := .right (b "0") (b "111001110011100111") (b "00111") (b "11011") (.periodic (b "11111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))) (.lit (b "111")) 3 5
theorem decH147 : decOp147.exec table decZ147 = some decZ148 := by decide +kernel
theorem decR147 (e : Nat → Nat) : run0 table (clock 0 0 0 5 0 e) (decZ147.eval e) = some (decZ148.eval e) := by
  simpa only [decOp147,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp147 decH147 e
def decZ149 : MZ := ⟨1,(.periodic (b "1101111011110111101111011") (b "11011") 3 (.periodic (b "11111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011")))))),(.lit (b "111"))⟩

def decOp148 : MAction := .steps 42
theorem decH148 : decOp148.exec table decZ148 = some decZ149 := by decide +kernel
theorem decR148 (e : Nat → Nat) : run0 table (clock 0 0 0 0 42 e) (decZ148.eval e) = some (decZ149.eval e) := by
  simpa only [decOp148,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp148 decH148 e
def decZ150 : MZ := ⟨1,(.periodic (b "110111101111011110111101111111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))),(.periodic (b "") (b "00111") 3 (.lit (b "111")))⟩

def decOp149 : MAction := .left (b "1101111011110111101111011") (b "") (b "11011") (b "00111") (.periodic (b "11111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))) (.lit (b "111")) 3 9
theorem decH149 : decOp149.exec table decZ149 = some decZ150 := by decide +kernel
theorem decR149 (e : Nat → Nat) : run0 table (clock 0 0 0 9 0 e) (decZ149.eval e) = some (decZ150.eval e) := by
  simpa only [decOp149,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp149 decH149 e
def decZ151 : MZ := ⟨1,(.periodic (b "1111011") (b "11011") 2 (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))))),(.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))⟩

def decOp150 : MAction := .steps 46
theorem decH150 : decOp150.exec table decZ150 = some decZ151 := by decide +kernel
theorem decR150 (e : Nat → Nat) : run0 table (clock 0 0 0 0 46 e) (decZ150.eval e) = some (decZ151.eval e) := by
  simpa only [decOp150,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp150 decH150 e
def decZ152 : MZ := ⟨1,(.periodic (b "1111011111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011")))),(.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def decOp151 : MAction := .left (b "1111011") (b "") (b "11011") (b "11100") (.periodic (b "111011111011") (b "111011") 1 (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011")))) (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))) 2 9
theorem decH151 : decOp151.exec table decZ151 = some decZ152 := by decide +kernel
theorem decR151 (e : Nat → Nat) : run0 table (clock 0 0 9 0 0 e) (decZ151.eval e) = some (decZ152.eval e) := by
  simpa only [decOp151,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp151 decH151 e
def decZ153 : MZ := ⟨1,(.periodic (b "1111011111011111011110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp152 : MAction := .left (b "1111011111011111011") (b "") (b "111011") (b "011100") (.periodic (b "110111110111110111110111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))) (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 1 10
theorem decH152 : decOp152.exec table decZ152 = some decZ153 := by decide +kernel
theorem decR152 (e : Nat → Nat) : run0 table (clock 0 10 0 0 0 e) (decZ152.eval e) = some (decZ153.eval e) := by
  simpa only [decOp152,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp152 decH152 e
def decZ154 : MZ := ⟨2,(.periodic (b "01111101111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp153 : MAction := .steps 64
theorem decH153 : decOp153.exec table decZ153 = some decZ154 := by decide +kernel
theorem decR153 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ153.eval e) = some (decZ154.eval e) := by
  simpa only [decOp153,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp153 decH153 e
def decZ155 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp154 : MAction := .steps 48
theorem decH154 : decOp154.exec table decZ154 = some decZ155 := by decide +kernel
theorem decR154 (e : Nat → Nat) : run0 table (clock 0 0 0 0 48 e) (decZ154.eval e) = some (decZ155.eval e) := by
  simpa only [decOp154,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp154 decH154 e
def decZ156 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp155 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH155 : decOp155.exec table decZ155 = some decZ156 := by decide +kernel
theorem decR155 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ155.eval e) = some (decZ156.eval e) := by
  simpa only [decOp155,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp155 decH155 e
def decZ157 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp156 : MAction := .steps 64
theorem decH156 : decOp156.exec table decZ156 = some decZ157 := by decide +kernel
theorem decR156 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ156.eval e) = some (decZ157.eval e) := by
  simpa only [decOp156,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp156 decH156 e
def decZ158 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp157 : MAction := .steps 9
theorem decH157 : decOp157.exec table decZ157 = some decZ158 := by decide +kernel
theorem decR157 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (decZ157.eval e) = some (decZ158.eval e) := by
  simpa only [decOp157,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp157 decH157 e
def decZ159 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "01110011100111001110011100111001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp158 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "001110011100111000000111001110001110001110001110011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 17
theorem decH158 : decOp158.exec table decZ158 = some decZ159 := by decide +kernel
theorem decR158 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (decZ158.eval e) = some (decZ159.eval e) := by
  simpa only [decOp158,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp158 decH158 e

def decOp159 : MAction := .steps 64
theorem decH159 : decOp159.exec table decZ159 = some decZ160 := by decide +kernel
theorem decR159 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ159.eval e) = some (decZ160.eval e) := by
  simpa only [decOp159,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp159 decH159 e

theorem decPart144 (e : Nat → Nat) : run0 table (clock 26 10 9 23 407 e) (decZ144.eval e) = some (decZ160.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR144 e) (decR145 e)) (clockJoin (decR146 e) (decR147 e))) (clockJoin (clockJoin (decR148 e) (decR149 e)) (clockJoin (decR150 e) (decR151 e)))) (clockJoin (clockJoin (clockJoin (decR152 e) (decR153 e)) (clockJoin (decR154 e) (decR155 e))) (clockJoin (clockJoin (decR156 e) (decR157 e)) (clockJoin (decR158 e) (decR159 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

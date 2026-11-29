import Raw44Multi594PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi594Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ161 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1110011100111001110011100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp160 : MAction := .steps 64
theorem zeroH160 : zeroOp160.exec table zeroZ160 = some zeroZ161 := by decide +kernel
theorem zeroR160 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ160.eval e) = some (zeroZ161.eval e) := by
  simpa only [zeroOp160,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp160 zeroH160 e
def zeroZ162 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1111100111001111111110011100011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp161 : MAction := .steps 64
theorem zeroH161 : zeroOp161.exec table zeroZ161 = some zeroZ162 := by decide +kernel
theorem zeroR161 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ161.eval e) = some (zeroZ162.eval e) := by
  simpa only [zeroOp161,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp161 zeroH161 e
def zeroZ163 : MZ := ⟨0,(.periodic (b "1101011110101010111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "00011100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp162 : MAction := .steps 64
theorem zeroH162 : zeroOp162.exec table zeroZ162 = some zeroZ163 := by decide +kernel
theorem zeroR162 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ162.eval e) = some (zeroZ163.eval e) := by
  simpa only [zeroOp162,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp162 zeroH162 e
def zeroZ164 : MZ := ⟨1,(.periodic (b "011110111101111010111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000100011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp163 : MAction := .steps 64
theorem zeroH163 : zeroOp163.exec table zeroZ163 = some zeroZ164 := by decide +kernel
theorem zeroR163 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ163.eval e) = some (zeroZ164.eval e) := by
  simpa only [zeroOp163,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp163 zeroH163 e
def zeroZ165 : MZ := ⟨1,(.periodic (b "111101111011110111111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp164 : MAction := .steps 64
theorem zeroH164 : zeroOp164.exec table zeroZ164 = some zeroZ165 := by decide +kernel
theorem zeroR164 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ164.eval e) = some (zeroZ165.eval e) := by
  simpa only [zeroOp164,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp164 zeroH164 e
def zeroZ166 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0000111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp165 : MAction := .steps 61
theorem zeroH165 : zeroOp165.exec table zeroZ165 = some zeroZ166 := by decide +kernel
theorem zeroR165 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ165.eval e) = some (zeroZ166.eval e) := by
  simpa only [zeroOp165,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp165 zeroH165 e
def zeroZ167 : MZ := ⟨1,(.lit (b "011110111101111011110111101111011")),(.periodic (b "00") (b "00111") 0 (.periodic (b "00111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp166 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "00111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH166 : zeroOp166.exec table zeroZ166 = some zeroZ167 := by decide +kernel
theorem zeroR166 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ166.eval e) = some (zeroZ167.eval e) := by
  simpa only [zeroOp166,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp166 zeroH166 e
def zeroZ168 : MZ := ⟨3,(.lit (b "01")),(.periodic (b "1111001110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp167 : MAction := .steps 64
theorem zeroH167 : zeroOp167.exec table zeroZ167 = some zeroZ168 := by decide +kernel
theorem zeroR167 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ167.eval e) = some (zeroZ168.eval e) := by
  simpa only [zeroOp167,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp167 zeroH167 e
def zeroZ169 : MZ := ⟨5,(.lit (b "00101011")),(.periodic (b "01110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp168 : MAction := .steps 9
theorem zeroH168 : zeroOp168.exec table zeroZ168 = some zeroZ169 := by decide +kernel
theorem zeroR168 (e : Nat → Nat) : run0 table (clock 0 0 0 0 9 e) (zeroZ168.eval e) = some (zeroZ169.eval e) := by
  simpa only [zeroOp168,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp168 zeroH168 e
def zeroZ170 : MZ := ⟨5,(.periodic (b "0010") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "0111001110011100111001110011100111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp169 : MAction := .right (b "0010") (b "01110011100111001110011100111") (b "00111") (b "10111") (.lit (b "1011")) (.periodic (b "00111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 17
theorem zeroH169 : zeroOp169.exec table zeroZ169 = some zeroZ170 := by decide +kernel
theorem zeroR169 (e : Nat → Nat) : run0 table (clock 17 0 0 0 0 e) (zeroZ169.eval e) = some (zeroZ170.eval e) := by
  simpa only [zeroOp169,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp169 zeroH169 e
def zeroZ171 : MZ := ⟨5,(.periodic (b "10111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111001110011100111001110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp170 : MAction := .steps 64
theorem zeroH170 : zeroOp170.exec table zeroZ170 = some zeroZ171 := by decide +kernel
theorem zeroR170 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ170.eval e) = some (zeroZ171.eval e) := by
  simpa only [zeroOp170,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp170 zeroH170 e
def zeroZ172 : MZ := ⟨3,(.periodic (b "10110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "111110011100000111001110011100111000011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp171 : MAction := .steps 64
theorem zeroH171 : zeroOp171.exec table zeroZ171 = some zeroZ172 := by decide +kernel
theorem zeroR171 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ171.eval e) = some (zeroZ172.eval e) := by
  simpa only [zeroOp171,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp171 zeroH171 e
def zeroZ173 : MZ := ⟨2,(.periodic (b "01110111101111011110111110111101111011110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "011100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp172 : MAction := .steps 64
theorem zeroH172 : zeroOp172.exec table zeroZ172 = some zeroZ173 := by decide +kernel
theorem zeroR172 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ172.eval e) = some (zeroZ173.eval e) := by
  simpa only [zeroOp172,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp172 zeroH172 e
def zeroZ174 : MZ := ⟨3,(.periodic (b "0111110111101111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "1001110011100011100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp173 : MAction := .steps 64
theorem zeroH173 : zeroOp173.exec table zeroZ173 = some zeroZ174 := by decide +kernel
theorem zeroR173 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ173.eval e) = some (zeroZ174.eval e) := by
  simpa only [zeroOp173,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp173 zeroH173 e
def zeroZ175 : MZ := ⟨1,(.periodic (b "01111011110111101111011110111") (b "10111") 0 (.lit (b "1011"))),(.periodic (b "000011100111001110011100011100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp174 : MAction := .steps 15
theorem zeroH174 : zeroOp174.exec table zeroZ174 = some zeroZ175 := by decide +kernel
theorem zeroR174 (e : Nat → Nat) : run0 table (clock 0 0 0 0 15 e) (zeroZ174.eval e) = some (zeroZ175.eval e) := by
  simpa only [zeroOp174,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp174 zeroH174 e

def zeroOp175 : MAction := .left (b "01111011110111101111011110111") (b "00") (b "10111") (b "00111") (.lit (b "1011")) (.periodic (b "0011100111001110011100011100111001110011111111100011100111000111000") (b "111000") 1 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH175 : zeroOp175.exec table zeroZ175 = some zeroZ176 := by decide +kernel
theorem zeroR175 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ175.eval e) = some (zeroZ176.eval e) := by
  simpa only [zeroOp175,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp175 zeroH175 e

theorem zeroPart160 (e : Nat → Nat) : run0 table (clock 35 0 0 0 725 e) (zeroZ160.eval e) = some (zeroZ176.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR160 e) (zeroR161 e)) (clockJoin (zeroR162 e) (zeroR163 e))) (clockJoin (clockJoin (zeroR164 e) (zeroR165 e)) (clockJoin (zeroR166 e) (zeroR167 e)))) (clockJoin (clockJoin (clockJoin (zeroR168 e) (zeroR169 e)) (clockJoin (zeroR170 e) (zeroR171 e))) (clockJoin (clockJoin (zeroR172 e) (zeroR173 e)) (clockJoin (zeroR174 e) (zeroR175 e)))))

end BB6Coverage.Agent16.Raw44Multi594Packed

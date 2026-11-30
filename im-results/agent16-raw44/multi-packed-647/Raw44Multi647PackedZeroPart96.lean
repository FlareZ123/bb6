import Raw44Multi647PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi647Packed
open BB6Coverage Agent31Pump Auto Multi
def zeroZ97 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111001110011100111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp96 : MAction := .steps 64
theorem zeroH96 : zeroOp96.exec table zeroZ96 = some zeroZ97 := by decide +kernel
theorem zeroR96 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ96.eval e) = some (zeroZ97.eval e) := by
  simpa only [zeroOp96,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp96 zeroH96 e
def zeroZ98 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0111111001110110011111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp97 : MAction := .steps 64
theorem zeroH97 : zeroOp97.exec table zeroZ97 = some zeroZ98 := by decide +kernel
theorem zeroR97 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ97.eval e) = some (zeroZ98.eval e) := by
  simpa only [zeroOp97,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp97 zeroH97 e
def zeroZ99 : MZ := ⟨5,(.periodic (b "1011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "0011111111101110011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp98 : MAction := .steps 64
theorem zeroH98 : zeroOp98.exec table zeroZ98 = some zeroZ99 := by decide +kernel
theorem zeroR98 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ98.eval e) = some (zeroZ99.eval e) := by
  simpa only [zeroOp98,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp98 zeroH98 e
def zeroZ100 : MZ := ⟨4,(.periodic (b "1111101111111011111110111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1010011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp99 : MAction := .steps 64
theorem zeroH99 : zeroOp99.exec table zeroZ99 = some zeroZ100 := by decide +kernel
theorem zeroR99 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ99.eval e) = some (zeroZ100.eval e) := by
  simpa only [zeroOp99,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp99 zeroH99 e
def zeroZ101 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp100 : MAction := .steps 57
theorem zeroH100 : zeroOp100.exec table zeroZ100 = some zeroZ101 := by decide +kernel
theorem zeroR100 (e : Nat → Nat) : run0 table (clock 0 0 0 0 57 e) (zeroZ100.eval e) = some (zeroZ101.eval e) := by
  simpa only [zeroOp100,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp100 zeroH100 e
def zeroZ102 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp101 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH101 : zeroOp101.exec table zeroZ101 = some zeroZ102 := by decide +kernel
theorem zeroR101 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ101.eval e) = some (zeroZ102.eval e) := by
  simpa only [zeroOp101,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp101 zeroH101 e
def zeroZ103 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp102 : MAction := .steps 61
theorem zeroH102 : zeroOp102.exec table zeroZ102 = some zeroZ103 := by decide +kernel
theorem zeroR102 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ102.eval e) = some (zeroZ103.eval e) := by
  simpa only [zeroOp102,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp102 zeroH102 e
def zeroZ104 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "11110011100111001110011100111001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp103 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH103 : zeroOp103.exec table zeroZ103 = some zeroZ104 := by decide +kernel
theorem zeroR103 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ103.eval e) = some (zeroZ104.eval e) := by
  simpa only [zeroOp103,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp103 zeroH103 e
def zeroZ105 : MZ := ⟨5,(.periodic (b "0010101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011100111001110011100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp104 : MAction := .steps 64
theorem zeroH104 : zeroOp104.exec table zeroZ104 = some zeroZ105 := by decide +kernel
theorem zeroR104 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ104.eval e) = some (zeroZ105.eval e) := by
  simpa only [zeroOp104,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp104 zeroH104 e
def zeroZ106 : MZ := ⟨1,(.periodic (b "0101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "011111100000111000001110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp105 : MAction := .steps 64
theorem zeroH105 : zeroOp105.exec table zeroZ105 = some zeroZ106 := by decide +kernel
theorem zeroR105 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ105.eval e) = some (zeroZ106.eval e) := by
  simpa only [zeroOp105,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp105 zeroH105 e
def zeroZ107 : MZ := ⟨1,(.periodic (b "10111101111011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp106 : MAction := .steps 64
theorem zeroH106 : zeroOp106.exec table zeroZ106 = some zeroZ107 := by decide +kernel
theorem zeroR106 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ106.eval e) = some (zeroZ107.eval e) := by
  simpa only [zeroOp106,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp106 zeroH106 e
def zeroZ108 : MZ := ⟨1,(.periodic (b "11011110111101111011110111101") (b "11101") 0 (.lit (b "1"))),(.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp107 : MAction := .steps 17
theorem zeroH107 : zeroOp107.exec table zeroZ107 = some zeroZ108 := by decide +kernel
theorem zeroR107 (e : Nat → Nat) : run0 table (clock 0 0 0 0 17 e) (zeroZ107.eval e) = some (zeroZ108.eval e) := by
  simpa only [zeroOp107,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp107 zeroH107 e
def zeroZ109 : MZ := ⟨1,(.lit (b "110111101111011110111101111011")),(.periodic (b "") (b "00111") 0 (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp108 : MAction := .left (b "11011110111101111011110111101") (b "") (b "11101") (b "00111") (.lit (b "1")) (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 9
theorem zeroH108 : zeroOp108.exec table zeroZ108 = some zeroZ109 := by decide +kernel
theorem zeroR108 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (zeroZ108.eval e) = some (zeroZ109.eval e) := by
  simpa only [zeroOp108,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp108 zeroH108 e
def zeroZ110 : MZ := ⟨4,(.lit (b "111")),(.periodic (b "11110011100111001110011100111") (b "00111") 0 (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))))⟩

def zeroOp109 : MAction := .steps 61
theorem zeroH109 : zeroOp109.exec table zeroZ109 = some zeroZ110 := by decide +kernel
theorem zeroR109 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ109.eval e) = some (zeroZ110.eval e) := by
  simpa only [zeroOp109,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp109 zeroH109 e
def zeroZ111 : MZ := ⟨4,(.periodic (b "11") (b "11101") 0 (.lit (b "1"))),(.periodic (b "1111001110011100111001110011100111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111"))))⟩

def zeroOp110 : MAction := .right (b "11") (b "11110011100111001110011100111") (b "00111") (b "11101") (.lit (b "1")) (.periodic (b "00111001110011100011111101110011100011100011100111000111000111") (b "000111") 1 (.periodic (b "111011100111") (b "00111") 3 (.lit (b "111")))) 0 19
theorem zeroH110 : zeroOp110.exec table zeroZ110 = some zeroZ111 := by decide +kernel
theorem zeroR110 (e : Nat → Nat) : run0 table (clock 19 0 0 0 0 e) (zeroZ110.eval e) = some (zeroZ111.eval e) := by
  simpa only [zeroOp110,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp110 zeroH110 e

def zeroOp111 : MAction := .steps 64
theorem zeroH111 : zeroOp111.exec table zeroZ111 = some zeroZ112 := by decide +kernel
theorem zeroR111 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (zeroZ111.eval e) = some (zeroZ112.eval e) := by
  simpa only [zeroOp111,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp111 zeroH111 e

theorem zeroPart96 (e : Nat → Nat) : run0 table (clock 56 0 0 0 708 e) (zeroZ96.eval e) = some (zeroZ112.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (zeroR96 e) (zeroR97 e)) (clockJoin (zeroR98 e) (zeroR99 e))) (clockJoin (clockJoin (zeroR100 e) (zeroR101 e)) (clockJoin (zeroR102 e) (zeroR103 e)))) (clockJoin (clockJoin (clockJoin (zeroR104 e) (zeroR105 e)) (clockJoin (zeroR106 e) (zeroR107 e))) (clockJoin (clockJoin (zeroR108 e) (zeroR109 e)) (clockJoin (zeroR110 e) (zeroR111 e)))))

end BB6Coverage.Agent16.Raw44Multi647Packed

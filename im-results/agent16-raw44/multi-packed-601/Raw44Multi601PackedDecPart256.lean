import Raw44Multi601PackedDecBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi
def decZ257 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp256 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH256 : decOp256.exec table decZ256 = some decZ257 := by decide +kernel
theorem decR256 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ256.eval e) = some (decZ257.eval e) := by
  simpa only [decOp256,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp256 decH256 e
def decZ258 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp257 : MAction := .steps 64
theorem decH257 : decOp257.exec table decZ257 = some decZ258 := by decide +kernel
theorem decR257 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ257.eval e) = some (decZ258.eval e) := by
  simpa only [decOp257,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp257 decH257 e
def decZ259 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp258 : MAction := .steps 1
theorem decH258 : decOp258.exec table decZ258 = some decZ259 := by decide +kernel
theorem decR258 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ258.eval e) = some (decZ259.eval e) := by
  simpa only [decOp258,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp258 decH258 e
def decZ260 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp259 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 21
theorem decH259 : decOp259.exec table decZ259 = some decZ260 := by decide +kernel
theorem decR259 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (decZ259.eval e) = some (decZ260.eval e) := by
  simpa only [decOp259,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp259 decH259 e
def decZ261 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "111001110011100111001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp260 : MAction := .steps 64
theorem decH260 : decOp260.exec table decZ260 = some decZ261 := by decide +kernel
theorem decR260 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ260.eval e) = some (decZ261.eval e) := by
  simpa only [decOp260,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp260 decH260 e
def decZ262 : MZ := ⟨4,(.periodic (b "11011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11001110011100111001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp261 : MAction := .steps 64
theorem decH261 : decOp261.exec table decZ261 = some decZ262 := by decide +kernel
theorem decR261 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ261.eval e) = some (decZ262.eval e) := by
  simpa only [decOp261,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp261 decH261 e
def decZ263 : MZ := ⟨5,(.periodic (b "101011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1001110011100111000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp262 : MAction := .steps 64
theorem decH262 : decOp262.exec table decZ262 = some decZ263 := by decide +kernel
theorem decR262 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ262.eval e) = some (decZ263.eval e) := by
  simpa only [decOp262,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp262 decH262 e
def decZ264 : MZ := ⟨0,(.periodic (b "1101011110111101111011110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "000111001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp263 : MAction := .steps 64
theorem decH263 : decOp263.exec table decZ263 = some decZ264 := by decide +kernel
theorem decR263 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ263.eval e) = some (decZ264.eval e) := by
  simpa only [decOp263,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp263 decH263 e
def decZ265 : MZ := ⟨1,(.periodic (b "110111101111011110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "0011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp264 : MAction := .steps 64
theorem decH264 : decOp264.exec table decZ264 = some decZ265 := by decide +kernel
theorem decR264 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ264.eval e) = some (decZ265.eval e) := by
  simpa only [decOp264,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp264 decH264 e
def decZ266 : MZ := ⟨1,(.periodic (b "11110111101111011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp265 : MAction := .steps 25
theorem decH265 : decOp265.exec table decZ265 = some decZ266 := by decide +kernel
theorem decR265 (e : Nat → Nat) : run0 table (clock 0 0 0 0 25 e) (decZ265.eval e) = some (decZ266.eval e) := by
  simpa only [decOp265,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp265 decH265 e
def decZ267 : MZ := ⟨1,(.lit (b "11110111101111011110111101111011")),(.periodic (b "") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp266 : MAction := .left (b "11110111101111011110111101111") (b "") (b "01111") (b "11100") (.lit (b "011")) (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 9
theorem decH266 : decOp266.exec table decZ266 = some decZ267 := by decide +kernel
theorem decR266 (e : Nat → Nat) : run0 table (clock 9 0 0 0 0 e) (decZ266.eval e) = some (decZ267.eval e) := by
  simpa only [decOp266,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp266 decH266 e
def decZ268 : MZ := ⟨5,(.lit (b "1011")),(.periodic (b "111001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp267 : MAction := .steps 64
theorem decH267 : decOp267.exec table decZ267 = some decZ268 := by decide +kernel
theorem decR267 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ267.eval e) = some (decZ268.eval e) := by
  simpa only [decOp267,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp267 decH267 e
def decZ269 : MZ := ⟨0,(.lit (b "11011")),(.periodic (b "11001110011100111001110011100") (b "11100") 0 (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))))⟩

def decOp268 : MAction := .steps 1
theorem decH268 : decOp268.exec table decZ268 = some decZ269 := by decide +kernel
theorem decR268 (e : Nat → Nat) : run0 table (clock 0 0 0 0 1 e) (decZ268.eval e) = some (decZ269.eval e) := by
  simpa only [decOp268,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp268 decH268 e
def decZ270 : MZ := ⟨0,(.periodic (b "11") (b "01111") 0 (.lit (b "011"))),(.periodic (b "1100111001110011100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp269 : MAction := .right (b "11") (b "11001110011100111001110011100") (b "11100") (b "01111") (.lit (b "011")) (.periodic (b "11100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111"))))) 0 21
theorem decH269 : decOp269.exec table decZ269 = some decZ270 := by decide +kernel
theorem decR269 (e : Nat → Nat) : run0 table (clock 21 0 0 0 0 e) (decZ269.eval e) = some (decZ270.eval e) := by
  simpa only [decOp269,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp269 decH269 e
def decZ271 : MZ := ⟨2,(.periodic (b "1011110111101111") (b "01111") 0 (.lit (b "011"))),(.periodic (b "11100111001110011100111001110011100111001110011100111011001111110111001110001110011100011100011100011100") (b "011100") 1 (.periodic (b "") (b "11100") 2 (.periodic (b "00011100111001110011100111") (b "00111") 3 (.lit (b "111")))))⟩

def decOp270 : MAction := .steps 64
theorem decH270 : decOp270.exec table decZ270 = some decZ271 := by decide +kernel
theorem decR270 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ270.eval e) = some (decZ271.eval e) := by
  simpa only [decOp270,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp270 decH270 e

def decOp271 : MAction := .steps 64
theorem decH271 : decOp271.exec table decZ271 = some decZ272 := by decide +kernel
theorem decR271 (e : Nat → Nat) : run0 table (clock 0 0 0 0 64 e) (decZ271.eval e) = some (decZ272.eval e) := by
  simpa only [decOp271,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table decOp271 decH271 e

theorem decPart256 (e : Nat → Nat) : run0 table (clock 60 0 0 0 603 e) (decZ256.eval e) = some (decZ272.eval e) :=
  (clockJoin (clockJoin (clockJoin (clockJoin (decR256 e) (decR257 e)) (clockJoin (decR258 e) (decR259 e))) (clockJoin (clockJoin (decR260 e) (decR261 e)) (clockJoin (decR262 e) (decR263 e)))) (clockJoin (clockJoin (clockJoin (decR264 e) (decR265 e)) (clockJoin (decR266 e) (decR267 e))) (clockJoin (clockJoin (decR268 e) (decR269 e)) (clockJoin (decR270 e) (decR271 e)))))

end BB6Coverage.Agent16.Raw44Multi601Packed

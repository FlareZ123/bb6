import BiDFA
import Box6Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48E2B20F0
open BB6Coverage BB6Coverage.Agent16BiDFA
open BB6.Agent49Box6 (fromCodes)

-- Exact residual of Box11 E0=2, B1=20; F0 is the only hole.
def codes : Array Nat := #[8, 4, 11, 20, 17, 13, 11, 1, 2, 23, 25, 6]
def cert : Cert := ⟨[1, 2, 0, 3, 4, 5, 1, 5, 1, 5, 4, 6, 7, 8, 7, 9, 7, 8, 4, 6], [1, 2, 3, 2, 4, 5, 6, 7, 8, 6, 1, 5, 7, 2, 3, 9, 0, 7, 7, 6],
[
  ⟨0,false,0⟩, ⟨1,false,0⟩, ⟨1,false,3⟩, ⟨1,false,4⟩, ⟨2,true,0⟩, ⟨3,true,1⟩, ⟨4,false,5⟩, ⟨4,false,9⟩,
  ⟨5,true,3⟩, ⟨5,true,4⟩, ⟨6,true,5⟩, ⟨6,true,9⟩, ⟨7,false,6⟩, ⟨7,false,7⟩, ⟨7,false,8⟩, ⟨8,true,6⟩,
  ⟨8,true,8⟩, ⟨9,true,7⟩
],
[
  ⟨0,false,0⟩, ⟨1,false,5⟩, ⟨2,true,0⟩, ⟨2,true,1⟩, ⟨2,true,6⟩, ⟨3,false,1⟩, ⟨3,false,7⟩, ⟨4,false,2⟩,
  ⟨5,true,2⟩, ⟨5,true,5⟩, ⟨6,true,4⟩, ⟨6,true,9⟩, ⟨7,false,6⟩, ⟨7,false,9⟩, ⟨8,false,4⟩, ⟨9,true,7⟩
],
[
  ⟨0,false,0,0⟩, ⟨0,false,0,3⟩, ⟨0,false,0,8⟩, ⟨0,false,1,6⟩, ⟨0,false,1,9⟩, ⟨0,false,3,1⟩, ⟨0,false,3,2⟩, ⟨0,false,3,3⟩,
  ⟨0,false,3,4⟩, ⟨0,false,3,6⟩, ⟨0,false,3,7⟩, ⟨0,false,3,8⟩, ⟨0,false,3,9⟩, ⟨0,false,4,0⟩, ⟨0,false,4,3⟩, ⟨0,false,4,8⟩,
  ⟨0,false,5,0⟩, ⟨0,false,5,1⟩, ⟨0,false,5,2⟩, ⟨0,false,5,3⟩, ⟨0,false,5,4⟩, ⟨0,false,5,5⟩, ⟨0,false,5,6⟩, ⟨0,false,5,7⟩,
  ⟨0,false,5,8⟩, ⟨0,false,5,9⟩, ⟨0,false,6,0⟩, ⟨0,false,6,1⟩, ⟨0,false,6,2⟩, ⟨0,false,6,3⟩, ⟨0,false,6,4⟩, ⟨0,false,6,5⟩,
  ⟨0,false,6,6⟩, ⟨0,false,6,7⟩, ⟨0,false,6,8⟩, ⟨0,false,6,9⟩, ⟨0,false,7,0⟩, ⟨0,false,7,3⟩, ⟨0,false,7,6⟩, ⟨0,false,7,8⟩,
  ⟨0,false,7,9⟩, ⟨0,false,8,0⟩, ⟨0,false,8,1⟩, ⟨0,false,8,2⟩, ⟨0,false,8,3⟩, ⟨0,false,8,4⟩, ⟨0,false,8,5⟩, ⟨0,false,8,6⟩,
  ⟨0,false,8,7⟩, ⟨0,false,8,8⟩, ⟨0,false,8,9⟩, ⟨0,false,9,0⟩, ⟨0,false,9,1⟩, ⟨0,false,9,2⟩, ⟨0,false,9,3⟩, ⟨0,false,9,4⟩,
  ⟨0,false,9,5⟩, ⟨0,false,9,6⟩, ⟨0,false,9,7⟩, ⟨0,false,9,8⟩, ⟨0,false,9,9⟩, ⟨0,true,1,3⟩, ⟨0,true,1,4⟩, ⟨0,true,1,7⟩,
  ⟨0,true,1,8⟩, ⟨0,true,1,9⟩, ⟨0,true,3,3⟩, ⟨0,true,3,7⟩, ⟨0,true,3,8⟩, ⟨0,true,4,0⟩, ⟨0,true,4,1⟩, ⟨0,true,4,2⟩,
  ⟨0,true,4,3⟩, ⟨0,true,4,4⟩, ⟨0,true,4,5⟩, ⟨0,true,4,6⟩, ⟨0,true,4,7⟩, ⟨0,true,4,8⟩, ⟨0,true,4,9⟩, ⟨0,true,5,0⟩,
  ⟨0,true,5,1⟩, ⟨0,true,5,2⟩, ⟨0,true,5,3⟩, ⟨0,true,5,4⟩, ⟨0,true,5,5⟩, ⟨0,true,5,6⟩, ⟨0,true,5,7⟩, ⟨0,true,5,8⟩,
  ⟨0,true,5,9⟩, ⟨0,true,6,0⟩, ⟨0,true,6,1⟩, ⟨0,true,6,2⟩, ⟨0,true,6,3⟩, ⟨0,true,6,4⟩, ⟨0,true,6,5⟩, ⟨0,true,6,6⟩,
  ⟨0,true,6,7⟩, ⟨0,true,6,8⟩, ⟨0,true,6,9⟩, ⟨0,true,7,0⟩, ⟨0,true,7,1⟩, ⟨0,true,7,2⟩, ⟨0,true,7,3⟩, ⟨0,true,7,4⟩,
  ⟨0,true,7,5⟩, ⟨0,true,7,6⟩, ⟨0,true,7,7⟩, ⟨0,true,7,8⟩, ⟨0,true,7,9⟩, ⟨0,true,8,0⟩, ⟨0,true,8,1⟩, ⟨0,true,8,2⟩,
  ⟨0,true,8,3⟩, ⟨0,true,8,4⟩, ⟨0,true,8,5⟩, ⟨0,true,8,6⟩, ⟨0,true,8,7⟩, ⟨0,true,8,8⟩, ⟨0,true,8,9⟩, ⟨0,true,9,0⟩,
  ⟨0,true,9,1⟩, ⟨0,true,9,2⟩, ⟨0,true,9,3⟩, ⟨0,true,9,4⟩, ⟨0,true,9,5⟩, ⟨0,true,9,6⟩, ⟨0,true,9,7⟩, ⟨0,true,9,8⟩,
  ⟨0,true,9,9⟩, ⟨1,false,2,0⟩, ⟨1,false,2,1⟩, ⟨1,false,2,4⟩, ⟨1,false,2,7⟩, ⟨1,false,5,0⟩, ⟨1,false,5,1⟩, ⟨1,false,5,2⟩,
  ⟨1,false,5,4⟩, ⟨1,false,5,5⟩, ⟨1,false,5,6⟩, ⟨1,false,5,7⟩, ⟨1,false,5,9⟩, ⟨1,false,6,0⟩, ⟨1,false,6,1⟩, ⟨1,false,6,2⟩,
  ⟨1,false,6,4⟩, ⟨1,false,6,5⟩, ⟨1,false,6,6⟩, ⟨1,false,6,7⟩, ⟨1,false,6,9⟩, ⟨1,false,8,0⟩, ⟨1,false,8,1⟩, ⟨1,false,8,2⟩,
  ⟨1,false,8,4⟩, ⟨1,false,8,5⟩, ⟨1,false,8,6⟩, ⟨1,false,8,7⟩, ⟨1,false,8,9⟩, ⟨1,false,9,0⟩, ⟨1,false,9,1⟩, ⟨1,false,9,4⟩,
  ⟨1,false,9,7⟩, ⟨1,true,1,7⟩, ⟨1,true,3,4⟩, ⟨1,true,3,7⟩, ⟨1,true,3,9⟩, ⟨1,true,4,4⟩, ⟨1,true,4,7⟩, ⟨1,true,4,9⟩,
  ⟨1,true,5,0⟩, ⟨1,true,5,1⟩, ⟨1,true,5,4⟩, ⟨1,true,5,6⟩, ⟨1,true,5,7⟩, ⟨1,true,5,9⟩, ⟨1,true,6,0⟩, ⟨1,true,6,1⟩,
  ⟨1,true,6,2⟩, ⟨1,true,6,4⟩, ⟨1,true,6,5⟩, ⟨1,true,6,6⟩, ⟨1,true,6,7⟩, ⟨1,true,6,9⟩, ⟨1,true,7,0⟩, ⟨1,true,7,1⟩,
  ⟨1,true,7,2⟩, ⟨1,true,7,4⟩, ⟨1,true,7,5⟩, ⟨1,true,7,6⟩, ⟨1,true,7,7⟩, ⟨1,true,7,9⟩, ⟨1,true,8,0⟩, ⟨1,true,8,1⟩,
  ⟨1,true,8,2⟩, ⟨1,true,8,4⟩, ⟨1,true,8,5⟩, ⟨1,true,8,6⟩, ⟨1,true,8,7⟩, ⟨1,true,8,9⟩, ⟨1,true,9,4⟩, ⟨1,true,9,7⟩,
  ⟨1,true,9,9⟩, ⟨2,false,0,6⟩, ⟨2,false,0,9⟩, ⟨2,false,6,6⟩, ⟨2,false,6,9⟩, ⟨2,false,7,6⟩, ⟨2,false,7,9⟩, ⟨2,false,8,6⟩,
  ⟨2,false,8,9⟩, ⟨2,true,0,2⟩, ⟨2,true,0,6⟩, ⟨2,true,0,9⟩, ⟨2,true,3,2⟩, ⟨2,true,3,5⟩, ⟨2,true,3,6⟩, ⟨2,true,3,9⟩,
  ⟨2,true,4,2⟩, ⟨2,true,4,5⟩, ⟨2,true,4,6⟩, ⟨2,true,4,9⟩, ⟨2,true,5,2⟩, ⟨2,true,5,5⟩, ⟨2,true,5,6⟩, ⟨2,true,5,9⟩,
  ⟨2,true,6,2⟩, ⟨2,true,6,5⟩, ⟨2,true,6,6⟩, ⟨2,true,6,9⟩, ⟨2,true,7,2⟩, ⟨2,true,7,6⟩, ⟨2,true,7,9⟩, ⟨2,true,8,2⟩,
  ⟨2,true,8,5⟩, ⟨2,true,8,6⟩, ⟨2,true,8,9⟩, ⟨2,true,9,2⟩, ⟨2,true,9,5⟩, ⟨2,true,9,6⟩, ⟨2,true,9,9⟩, ⟨3,false,0,4⟩,
  ⟨3,false,0,7⟩, ⟨3,false,5,1⟩, ⟨3,false,5,4⟩, ⟨3,false,5,7⟩, ⟨3,false,6,4⟩, ⟨3,false,6,7⟩, ⟨3,false,7,4⟩, ⟨3,false,7,7⟩,
  ⟨3,false,8,4⟩, ⟨3,false,8,7⟩, ⟨3,false,9,1⟩, ⟨3,false,9,4⟩, ⟨3,false,9,7⟩, ⟨3,true,1,1⟩, ⟨3,true,1,4⟩, ⟨3,true,1,7⟩,
  ⟨3,true,3,1⟩, ⟨3,true,3,4⟩, ⟨3,true,3,7⟩, ⟨3,true,4,1⟩, ⟨3,true,4,4⟩, ⟨3,true,4,7⟩, ⟨3,true,5,1⟩, ⟨3,true,5,4⟩,
  ⟨3,true,5,7⟩, ⟨3,true,6,1⟩, ⟨3,true,6,4⟩, ⟨3,true,6,7⟩, ⟨3,true,7,1⟩, ⟨3,true,7,4⟩, ⟨3,true,7,7⟩, ⟨3,true,8,1⟩,
  ⟨3,true,8,4⟩, ⟨3,true,8,7⟩, ⟨3,true,9,1⟩, ⟨3,true,9,4⟩, ⟨3,true,9,7⟩, ⟨4,false,0,7⟩, ⟨4,false,3,6⟩, ⟨4,false,3,9⟩,
  ⟨4,false,5,2⟩, ⟨4,false,5,6⟩, ⟨4,false,5,9⟩, ⟨4,false,6,0⟩, ⟨4,false,6,2⟩, ⟨4,false,6,5⟩, ⟨4,false,6,6⟩, ⟨4,false,6,7⟩,
  ⟨4,false,6,9⟩, ⟨4,false,7,7⟩, ⟨4,false,8,0⟩, ⟨4,false,8,2⟩, ⟨4,false,8,5⟩, ⟨4,false,8,6⟩, ⟨4,false,8,7⟩, ⟨4,false,8,9⟩,
  ⟨4,false,9,0⟩, ⟨4,false,9,2⟩, ⟨4,false,9,5⟩, ⟨4,false,9,6⟩, ⟨4,false,9,9⟩, ⟨4,true,5,7⟩, ⟨4,true,6,4⟩, ⟨4,true,6,7⟩,
  ⟨4,true,6,9⟩, ⟨4,true,8,0⟩, ⟨4,true,8,1⟩, ⟨4,true,8,2⟩, ⟨4,true,8,4⟩, ⟨4,true,8,5⟩, ⟨4,true,8,6⟩, ⟨4,true,8,7⟩,
  ⟨4,true,8,9⟩, ⟨4,true,9,0⟩, ⟨4,true,9,1⟩, ⟨4,true,9,2⟩, ⟨4,true,9,4⟩, ⟨4,true,9,5⟩, ⟨4,true,9,6⟩, ⟨4,true,9,7⟩,
  ⟨4,true,9,9⟩, ⟨5,true,3,9⟩, ⟨5,true,4,9⟩, ⟨5,true,5,6⟩, ⟨5,true,5,9⟩, ⟨5,true,6,2⟩, ⟨5,true,6,5⟩, ⟨5,true,6,6⟩,
  ⟨5,true,6,9⟩, ⟨5,true,7,2⟩, ⟨5,true,7,5⟩, ⟨5,true,7,6⟩, ⟨5,true,7,9⟩, ⟨5,true,8,2⟩, ⟨5,true,8,5⟩, ⟨5,true,8,6⟩,
  ⟨5,true,8,9⟩, ⟨5,true,9,6⟩, ⟨5,true,9,9⟩
]⟩

theorem checked : check (fromCodes codes) cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible (fromCodes codes) m) : NeverHalts m :=
  Agent16BiDFA.never _ cert checked m hm
#print axioms checked
#print axioms never
end BB6.Agent48E2B20F0

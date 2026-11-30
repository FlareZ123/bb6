import H1142Section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142
open BB6Coverage BB6Coverage.Agent31Pump

def returnInput : List Bool := [false,true,false,true,true,false]
def returnFrame : List Bool := [false,false,false,false,true,false,false,true,false]
def returnOutput : List Bool := [false,true,false,true,false,true]

/-- Exact leftward six-cell return sweep, with both untouched tails arbitrary. -/
theorem return84 (L R : List Bool) :
    run0 p 84 (cfg 2 ([false] ++ returnInput ++ L) (returnFrame ++ R)) =
    some (cfg 2 ([false] ++ L) (returnFrame ++ returnOutput ++ R)) := by rfl

/-- Any number of complete six-cell blocks is consumed in exactly 84 moves per block. -/
theorem return84_many (n : Nat) (L R : List Bool) :
    run0 p (84*n) (cfg 2 ([false] ++ rep returnInput n ++ L) (returnFrame ++ R)) =
    some (cfg 2 ([false] ++ L) (returnFrame ++ rep returnOutput n ++ R)) :=
  sweepL p 2 [false] returnFrame returnInput returnOutput 84 return84 n L R

#print axioms return84
#print axioms return84_many
end BB6.Agent6H1142

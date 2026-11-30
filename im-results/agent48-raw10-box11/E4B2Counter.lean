import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E4B2Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,1⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

theorem entry (L : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[]⟩ =
      some ⟨2,[true] ++ L,[true]⟩ := by rfl

theorem leftpair (L R : List Bool) :
    run0 table 2 ⟨2,[true,false,true] ++ L,R⟩ =
      some ⟨2,[true] ++ L,[true,false] ++ R⟩ := by rfl

theorem zeroTurn (L R : List Bool) :
    run0 table 3 ⟨2,[true,false,false,false,true,true,true] ++ L,R⟩ =
      some ⟨4,[false,true,true,true] ++ L,[false,true,false] ++ R⟩ := by rfl

theorem oneTurn (L R : List Bool) :
    run0 table 4 ⟨2,[true,false,true,true,true,true,true] ++ L,R⟩ =
      some ⟨5,[true,true,true] ++ L,[false,false,true,false] ++ R⟩ := by rfl

theorem f111 (L R : List Bool) :
    run0 table 7 ⟨5,[true,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨5,L,[false,false,true,false,true,true] ++ R⟩ := by rfl

theorem f011 (L R : List Bool) :
    run0 table 7 ⟨5,[false,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨5,L,[false,false,true,false,true,true] ++ R⟩ := by rfl

theorem fu (L R : List Bool) :
    run0 table 14 ⟨5,[false,true,true,true,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨5,L,[false,false,true,false,true,true,false,true,true] ++ R⟩ := by rfl

theorem fzero (L R : List Bool) :
    run0 table 6 ⟨5,[false,false,false,true,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨4,[false,true,true,true] ++ L,[false,true,false,true,true] ++ R⟩ := by rfl

theorem eturn0 (L R : List Bool) :
    run0 table 3 ⟨4,[false,true,true,true] ++ L,[false,true,false,true] ++ R⟩ =
      some ⟨0,[false,false,true,true,true,true,true] ++ L,[true] ++ R⟩ := by rfl

theorem eturn1 (L R : List Bool) :
    run0 table 8 ⟨4,[false,true,true,true] ++ L,[false,true,false,true,true,false,true,true] ++ R⟩ =
      some ⟨4,[false,true,false,true,true,true,true,true] ++ L,[false,true,true,true] ++ R⟩ := by rfl

theorem ereturn (L R : List Bool) :
    run0 table 10 ⟨4,[false,true] ++ L,[false,true,true,true,false,true,true,false,true,true] ++ R⟩ =
      some ⟨4,[false,true,false,false,false,true,true,true] ++ L,[false,true,true,true] ++ R⟩ := by rfl

theorem efinish (L R : List Bool) :
    run0 table 5 ⟨4,[false,true] ++ L,[false,true,true,true,false,true] ++ R⟩ =
      some ⟨0,[false,false,false,false,true,true,true] ++ L,[true] ++ R⟩ := by rfl

theorem aR (L R : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[true,false,true] ++ R⟩ =
      some ⟨0,[false,false,true] ++ L,[true] ++ R⟩ := by rfl

theorem aend (L : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[true]⟩ =
      some ⟨0,[false,false,true] ++ L,[]⟩ := by rfl

theorem fover (R : List Bool) :
    run0 table 6 ⟨5,[],[false,false,true] ++ R⟩ =
      some ⟨4,[],[false,true,false,true,true] ++ R⟩ := by rfl

theorem eoverstart (R : List Bool) :
    run0 table 8 ⟨4,[],[false,true,false,true,true,false,true,true] ++ R⟩ =
      some ⟨4,[false,true,false,true,true],[false,true,true,true] ++ R⟩ := by rfl

theorem eoverlast (L R : List Bool) :
    run0 table 10 ⟨4,[false,true] ++ L,[false,true,true,true,false,true,true,false,true] ++ R⟩ =
      some ⟨4,[false,true,false,false,false,true,true,true] ++ L,[false,true,true] ++ R⟩ := by rfl

theorem eones (L R : List Bool) :
    run0 table 6 ⟨4,[false,true] ++ L,[false,true,true,false,true] ++ R⟩ =
      some ⟨4,[false,true,true,true] ++ L,[false,true,true] ++ R⟩ := by rfl

theorem eoverend (L : List Bool) :
    run0 table 9 ⟨4,[false,true] ++ L,[false,true,true]⟩ =
      some ⟨0,[false,false,true,true,true,true,true] ++ L,[]⟩ := by rfl

theorem fstart (L : List Bool) :
    run0 table 6 ⟨0,[false,false,true,true] ++ L,[]⟩ =
      some ⟨5,L,[false,false,true,false,true]⟩ := by rfl

theorem frem1 (L R : List Bool) :
    run0 table 6 ⟨5,[true,false,false,false,true,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨4,[false,false,true,true,true] ++ L,[false,true,false,true,true] ++ R⟩ := by rfl

theorem frem2 (L R : List Bool) :
    run0 table 8 ⟨5,[true,true,false,false,false,true,true,true] ++ L,[false,false,true] ++ R⟩ =
      some ⟨4,[false,true,true,true] ++ L,[false,true,false,true,false,true,true] ++ R⟩ := by rfl

theorem seed : run0 table 952 ⟨0,[],[]⟩ = some ⟨0,[false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true],[]⟩ := by rfl

theorem emarker (L R : List Bool) :
    run0 table 8 ⟨4,[false,false,true,true,true] ++ L,[false,true,false,true,true,false,true,true] ++ R⟩ =
      some ⟨4,[false,true,false,true,true,false,true,true,true] ++ L,[false,true,true,true] ++ R⟩ := by rfl

theorem finalMarker (R : List Bool) :
    run0 table 6 ⟨5,[true,false,true,true],[false,false,true] ++ R⟩ =
      some ⟨4,[true,true],[false,true,false,true,true] ++ R⟩ := by rfl

#print axioms emarker
#print axioms finalMarker
#print axioms seed
#print axioms ereturn
#print axioms eoverlast
end BB6.Agent48E4B2Counter

import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E4B2Index8
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

theorem table_eq : table = fromCodes #[8,22,11,2,17,13,11,8,4,25,14,2] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem seed : run0 table 96 ⟨0,[],[]⟩ =
    some ⟨0,[false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,false,true,true],[]⟩ := by rfl

theorem entry (L : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[]⟩ =
      some ⟨2,[true] ++ L,[true]⟩ := by rfl

theorem leftP (L R : List Bool) :
    run0 table 2 ⟨2,[true,false,true] ++ L,R⟩ =
      some ⟨2,[true] ++ L,[true,false] ++ R⟩ := by rfl

theorem leftU (L R : List Bool) :
    run0 table 8 ⟨2,[true,false,true,true,true] ++ L,R⟩ =
      some ⟨2,[true] ++ L,[true,true,true,false] ++ R⟩ := by rfl

theorem zeroTurn (L R : List Bool) :
    run0 table 6 ⟨2,[true,false,false,false,true] ++ L,R⟩ =
      some ⟨0,[false,false,true,true,true] ++ L,R⟩ := by rfl

theorem rightZ (L R : List Bool) :
    run0 table 4 ⟨0,[false] ++ L,[true,true,true,false] ++ R⟩ =
      some ⟨0,[false,false,false,false,true] ++ L,R⟩ := by rfl

theorem rightP (L R : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[true,false] ++ R⟩ =
      some ⟨0,[false,false,true] ++ L,R⟩ := by rfl

theorem rightEnd (L : List Bool) :
    run0 table 2 ⟨0,[false] ++ L,[true]⟩ =
      some ⟨0,[false,false,true] ++ L,[]⟩ := by rfl

theorem overflowStart (R : List Bool) :
    run0 table 13 ⟨2,[true,false,true,true],R⟩ =
      some ⟨0,[true,false,true,false,true,true],[false] ++ R⟩ := by rfl

theorem overflowZ (L R : List Bool) :
    run0 table 4 ⟨0,[true,false,true] ++ L,[false,true,true,true,false] ++ R⟩ =
      some ⟨0,[true,false,true,false,false,false,true] ++ L,[false] ++ R⟩ := by rfl

theorem overflowPair (L R : List Bool) :
    run0 table 12 ⟨0,[true,false,true] ++ L,[false,true,false,true,false] ++ R⟩ =
      some ⟨0,[true,false,true,false,true,true,true] ++ L,[false] ++ R⟩ := by rfl

theorem overflowEvenEnd (L : List Bool) :
    run0 table 12 ⟨0,[true,false,true] ++ L,[false,true]⟩ =
      some ⟨0,[false,false,true,false,true,true,true] ++ L,[]⟩ := by rfl

theorem overflowOddEnd (L : List Bool) :
    run0 table 19 ⟨0,[true,false,true] ++ L,[false,true,false,true]⟩ =
      some ⟨0,[false,false,true,true,false,true,false,true,true,true] ++ L,[]⟩ := by rfl

theorem markedStart (L : List Bool) :
    run0 table 9 ⟨0,[false,false,true,true,false,true] ++ L,[]⟩ =
      some ⟨2,[true] ++ L,[true,false,true,true,false,true]⟩ := by rfl

theorem markedFinish (L : List Bool) :
    run0 table 16 ⟨0,[false] ++ L,[true,false,true,true,false,true]⟩ =
      some ⟨0,[false,false,true,false,true,true,true,false,true] ++ L,[]⟩ := by rfl

theorem markerCreate (L R : List Bool) :
    run0 table 14 ⟨0,[true,false,true] ++ L,[false,true,false,true,true,true,false] ++ R⟩ =
      some ⟨0,[true,false,false,false,true,false,true,true,true] ++ L,[false] ++ R⟩ := by rfl

theorem markerPair (L R : List Bool) :
    run0 table 12 ⟨0,[true,false,false,false,true,false,true,true,true] ++ L,[false,true,false,true,false] ++ R⟩ =
      some ⟨0,[true,false,true,false,true,true,false,false,true,false,true,true,true] ++ L,[false] ++ R⟩ := by rfl

theorem markerHit (L R : List Bool) :
    run0 table 8 ⟨2,[true,false,true,true,false,false,true] ++ L,R⟩ =
      some ⟨4,[true] ++ L,[false,true,false,true,true,false] ++ R⟩ := by rfl

#print axioms entry
#print axioms leftP
#print axioms leftU
#print axioms zeroTurn
#print axioms rightZ
#print axioms rightP
#print axioms rightEnd
#print axioms overflowStart
#print axioms overflowZ
#print axioms overflowPair
#print axioms overflowEvenEnd
#print axioms overflowOddEnd
#print axioms markedStart
#print axioms markedFinish
#print axioms markerCreate
#print axioms markerPair
#print axioms markerHit
#print axioms table_eq
#print axioms seed
end BB6.Agent48E4B2Index8

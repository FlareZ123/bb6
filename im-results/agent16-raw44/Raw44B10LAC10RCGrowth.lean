import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LAC10RC
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | _,_ => none

-- A is on the blank immediately to the left of a zero and 3n+3 ones.
def frame (n : Nat) : Z0 := ⟨0,[],false :: rep [true] (3*n+3)⟩

theorem entry : run0 table 7 ⟨0,[],[]⟩ = some (frame 0) := by decide

theorem scan (L R : List Bool) :
    run0 table 1 ⟨2,[true]++L,[true]++R⟩ = some ⟨2,[true]++[false]++L,R⟩ := by
  rfl

theorem fill (L R : List Bool) :
    run0 table 1 ⟨3,[false]++L,R⟩ = some ⟨3,L,[true]++R⟩ := by
  rfl

theorem growth (n : Nat) : run0 table (6*n+13) (frame n) = some (frame (n+1)) := by
  let k := 3*n+2
  have h1 : run0 table 2 (frame n) = some ⟨2,[true,true,true],rep [true] k⟩ := by
    unfold frame k
    rw [show 3*n+3 = (3*n+2)+1 by omega]
    rfl
  have h2 := sweepR table 2 [true] [] [true] [false] 1 scan k [true,true] []
  simp only [Nat.one_mul,List.nil_append,List.append_nil] at h2
  have h3 : run0 table 2 ⟨2,[true]++rep [false] k++[true,true],[]⟩ =
      some ⟨3,rep [false] (k+3)++[true,true],[]⟩ := by
    rfl
  have h4 := sweepL table 3 [] [] [false] [true] 1 fill (k+3) [true,true] []
  simp only [Nat.one_mul,List.nil_append,List.append_nil] at h4
  have h5 : run0 table 2 ⟨3,[true,true],rep [true] (k+3)⟩ = some (frame (n+1)) := by
    unfold frame k
    rw [show 3*(n+1)+3 = (3*n+2+3)+1 by omega]
    rfl
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 6*n+13 = 2+k+2+(k+3)+2 by dsimp [k]; omega]
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 7 (fun n => 6*n+13) entry (by intro n; omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10LAC10RC

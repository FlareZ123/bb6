import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0

-- Two authentic three-hole Raw44 B1=0RA cylinders. Every local rule has
-- arbitrary untouched tails; the positive-clock induction is source connected.
namespace BB6.Agent16Raw44B10RAA10LA
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def frame (n : Nat) : Z0 := ⟨3,rep [false,false] n ++ [false,false,true,true],[]⟩

theorem entry : run0 table 3 ⟨0,[],[]⟩ = some (frame 0) := by decide

theorem fill (L R : List Bool) :
    run0 table 2 ⟨3,[false,false]++L,R⟩ =
      some ⟨3,L,[true,true]++R⟩ := by rfl

theorem core (R : List Bool) :
    run0 table 7 ⟨3,[false,false,true,true],R⟩ =
      some ⟨2,[true,true,true],[true]++R⟩ := by rfl

theorem scan (L R : List Bool) :
    run0 table 2 ⟨2,[true]++L,[true]++[true,true]++R⟩ =
      some ⟨2,[true]++[false,false]++L,[true]++R⟩ := by rfl

theorem growth (n : Nat) : run0 table (4*n+10) (frame n) = some (frame (n+1)) := by
  have h1 := sweepL table 3 [] [] [false,false] [true,true] 2 fill n [false,false,true,true] []
  simp only [List.nil_append,List.append_nil] at h1
  have h2 := core (rep [true,true] n)
  have h3 := sweepR table 2 [true] [true] [true,true] [false,false] 2 scan n [true,true] []
  simp only [List.append_nil] at h3
  have h4 : run0 table 3 ⟨2,[true]++rep [false,false] n++[true,true],[true]⟩ =
      some ⟨3,[false,false,false,false]++rep [false,false] n++[true,true],[]⟩ := by rfl
  have he : [false,false,false,false]++rep [false,false] n++[true,true] =
      rep [false,false] (n+1)++[false,false,true,true] := by
    calc
      _ = [false,false]++([false,false]++rep [false,false] n)++[true,true] := rfl
      _ = [false,false]++(rep [false,false] n++[false,false])++[true,true] :=
        congrArg (fun xs => [false,false]++xs++[true,true]) (rep_snoc [false,false] n).symm
      _ = _ := by simp only [rep,List.append_assoc]
  rw [he] at h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 4*n+10 = 2*n+7+2*n+3 by omega]
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 3 (fun n => 4*n+10) entry (by intro n; omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RAA10LA

namespace BB6.Agent16Raw44B10RAA10LB
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def frame (n : Nat) : Z0 := ⟨3,rep [false,false] n ++ [false,false,true,true],[]⟩

theorem entry : run0 table 3 ⟨0,[],[]⟩ = some (frame 0) := by decide

theorem fill (L R : List Bool) :
    run0 table 2 ⟨3,[false,false]++L,R⟩ =
      some ⟨3,L,[true,true]++R⟩ := by rfl

theorem core (R : List Bool) :
    run0 table 9 ⟨3,[false,false,true,true],R⟩ =
      some ⟨2,[true,true,true],[true]++R⟩ := by rfl

theorem scan (L R : List Bool) :
    run0 table 2 ⟨2,[true]++L,[true]++[true,true]++R⟩ =
      some ⟨2,[true]++[false,false]++L,[true]++R⟩ := by rfl

theorem growth (n : Nat) : run0 table (4*n+12) (frame n) = some (frame (n+1)) := by
  have h1 := sweepL table 3 [] [] [false,false] [true,true] 2 fill n [false,false,true,true] []
  simp only [List.nil_append,List.append_nil] at h1
  have h2 := core (rep [true,true] n)
  have h3 := sweepR table 2 [true] [true] [true,true] [false,false] 2 scan n [true,true] []
  simp only [List.append_nil] at h3
  have h4 : run0 table 3 ⟨2,[true]++rep [false,false] n++[true,true],[true]⟩ =
      some ⟨3,[false,false,false,false]++rep [false,false] n++[true,true],[]⟩ := by rfl
  have he : [false,false,false,false]++rep [false,false] n++[true,true] =
      rep [false,false] (n+1)++[false,false,true,true] := by
    calc
      _ = [false,false]++([false,false]++rep [false,false] n)++[true,true] := rfl
      _ = [false,false]++(rep [false,false] n++[false,false])++[true,true] :=
        congrArg (fun xs => [false,false]++xs++[true,true]) (rep_snoc [false,false] n).symm
      _ = _ := by simp only [rep,List.append_assoc]
  rw [he] at h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 4*n+12 = 2*n+9+2*n+3 by omega]
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 3 (fun n => 4*n+12) entry (by intro n; omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RAA10LB

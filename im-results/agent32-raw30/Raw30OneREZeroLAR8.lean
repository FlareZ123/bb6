import Raw30OneREZeroLECounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLAR8
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent32Raw30OneREZeroLE (reps_add)

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

theorem seed : run0 table 20 ⟨0,[],[]⟩ = some ⟨5,[true,true,true,true,true],[true,false]⟩ := rfl
theorem pairK (b : Bool) (X Y : List Bool) :
    run0 table 2 ⟨5,true::X,true::b::Y⟩ =
      some ⟨5,b::true::false::X,Y⟩ := rfl
theorem gapK (b : Bool) (X Y : List Bool) :
    run0 table 6 ⟨5,true::X,false::true::true::b::Y⟩ =
      some ⟨5,b::true::true::true::true::X,Y⟩ := rfl
theorem enterA (X Y : List Bool) :
    run0 table 7 ⟨5,false::X,false::false::false::false::Y⟩ =
      some ⟨0,true::true::true::true::X,false::Y⟩ := rfl
theorem enterA1 (X Y : List Bool) :
    run0 table 9 ⟨5,true::X,false::false::false::false::Y⟩ =
      some ⟨0,true::true::true::true::X,false::Y⟩ := rfl
theorem enterB (X Y : List Bool) :
    run0 table 3 ⟨5,false::X,true::Y⟩ =
      some ⟨1,X,false::false::Y⟩ := rfl
theorem enterBfromA (X Y : List Bool) :
    run0 table 3 ⟨0,false::X,true::Y⟩ =
      some ⟨1,X,false::false::Y⟩ := rfl
theorem aOne (X Y : List Bool) :
    run0 table 1 ⟨0,true::X,Y⟩ = some ⟨0,X,true::Y⟩ := rfl
theorem bOne (X Y : List Bool) :
    run0 table 1 ⟨1,true::X,Y⟩ = some ⟨1,X,false::Y⟩ := rfl
theorem recover (X Y : List Bool) :
    run0 table 6 ⟨1,false::X,false::false::false::Y⟩ =
      some ⟨0,true::true::true::X,false::Y⟩ := rfl
theorem finish (X Y : List Bool) :
    run0 table 9 ⟨0,false::false::X,true::true::true::Y⟩ =
      some ⟨5,true::true::true::true::true::X,Y⟩ := rfl

theorem sweepA (n : Nat) (X Y : List Bool) :
    run0 table n ⟨0,rep [true] n ++ X,Y⟩ =
      some ⟨0,X,rep [true] n ++ Y⟩ := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    have H := join0 (aOne (rep [true] n ++ X) Y) (ih (true::Y))
    have hr : rep [true] n ++ true::Y = rep [true] (n+1) ++ Y := by
      rw [reps_add,List.append_assoc]; rfl
    rw [hr] at H
    simpa [rep,show n+1=1+n by omega] using H

theorem sweepB (n : Nat) (X Y : List Bool) :
    run0 table n ⟨1,rep [true] n ++ X,Y⟩ =
      some ⟨1,X,rep [false] n ++ Y⟩ := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    have H := join0 (bOne (rep [true] n ++ X) Y) (ih (false::Y))
    have hr : rep [false] n ++ false::Y = rep [false] (n+1) ++ Y := by
      rw [reps_add,List.append_assoc]; rfl
    rw [hr] at H
    simpa [rep,show n+1=1+n by omega] using H

/-- B sweeps a nonempty one-run and recovers A. All opaque tails are preserved. -/
theorem eraseRun (k : Nat) (X Y : List Bool) :
    run0 table (k+7) ⟨1,true::(rep [true] k ++ false::X),false::false::Y⟩ =
      some ⟨0,true::true::true::X,false::(rep [false] k ++ Y)⟩ := by
  have hr : rep [false] (k+1) ++ false::false::Y =
      false::false::false::(rep [false] k ++ Y) := by
    calc
      _ = rep [false] (k+1) ++ (rep [false] 2 ++ Y) := rfl
      _ = rep [false] (k+1+2) ++ Y := by simp only [reps_add,List.append_assoc]
      _ = rep [false] (3+k) ++ Y := by rw [show k+1+2=3+k by omega]
      _ = _ := by rw [reps_add,List.append_assoc]; rfl
  have H1 := sweepB (k+1) (false::X) (false::false::Y)
  rw [hr] at H1
  have H2 := join0 H1 (recover X (rep [false] k ++ Y))
  simpa [rep,show k+7=k+1+6 by omega] using H2

#print axioms sweepA
#print axioms sweepB
#print axioms eraseRun
end BB6.Agent32Raw30OneREZeroLAR8

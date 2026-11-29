import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LBSweeps
open BB6Coverage BB6Coverage.Agent31Pump

/-- The flag selects E1 = 0RC (101) or 0RE (117). -/
def table (b : Bool) : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, false, 2⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨true, true, 5⟩)
  | 4, true => some (some ⟨false, true, if b then 4 else 2⟩)
  | 5, false => some (some ⟨false, false, 0⟩)
  | _, _ => none
abbrev P : List Bool := [true,true]
abbrev Zeros : List Bool := [false,false]
def family (n : Nat) : Z0 := ⟨1, [], [false,true,true] ++ rep P n ++ [true,true,true,false]⟩

theorem entry (b : Bool) : run0 (table b) 24 ⟨0,[],[]⟩ = some (family 0) := by
  cases b <;> decide

theorem startSweep (b : Bool) (R : List Bool) :
    run0 (table b) 5 ⟨1,[],[false,true,true]++R⟩ = some ⟨4,[true,false,true,true],R⟩ := by
  cases b <;> rfl

theorem oneRight (b : Bool) (L R : List Bool) :
    run0 (table b) 2 ⟨4,[true]++L,P++R⟩ = some ⟨4,[true]++Zeros++L,R⟩ := by
  cases b <;> rfl

theorem turn (b : Bool) (L : List Bool) :
    run0 (table b) 8 ⟨4,[true]++L,[true,true,true,false]⟩ =
      some ⟨3,[false,false,false,false,false]++L,[false]⟩ := by
  cases b <;> rfl

theorem startLeft (b : Bool) (L : List Bool) :
    run0 (table b) 5 ⟨3,[false,false,false,false,false]++L,[false]⟩ =
      some ⟨3,L,[true,true,true,true,true,false]⟩ := by
  cases b <;> rfl

theorem oneLeft (b : Bool) (L R : List Bool) :
    run0 (table b) 2 ⟨3,Zeros++L,R⟩ = some ⟨3,L,P++R⟩ := by
  cases b <;> rfl

theorem finish (b : Bool) (R : List Bool) :
    run0 (table b) 3 ⟨3,[false,true,true],R⟩ = some ⟨1,[],[false,true,true]++R⟩ := by
  cases b <;> rfl

theorem growth (b : Bool) (n : Nat) :
    run0 (table b) (4*n+21) (family n) = some (family (n+1)) := by
  have h1 := startSweep b (rep P n ++ [true,true,true,false])
  have h2 := sweepR (table b) 4 [true] [] P Zeros 2 (oneRight b) n [false,true,true] [true,true,true,false]
  have h3 := turn b (rep Zeros n ++ [false,true,true])
  have h4 := startLeft b (rep Zeros n ++ [false,true,true])
  have h5 := sweepL (table b) 3 [] [] Zeros P 2 (oneLeft b) n [false,true,true] [true,true,true,true,true,false]
  have h6 := finish b (rep P n ++ [true,true,true,true,true,false])
  simp only [List.nil_append, List.append_assoc] at h1 h2 h3 h4 h5 h6
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  unfold family
  rw [show 4*n+21 = 5+2*n+8+5+2*n+3 by omega]
  have hr : rep P n ++ [true,true,true,true,true,false] = rep P (n+1) ++ [true,true,true,false] := by
    rw [rep]
    calc
      _ = (rep P n ++ P) ++ [true,true,true,false] := by rw [List.append_assoc]; rfl
      _ = _ := by rw [rep_snoc]
  simp only [List.append_assoc]
  rw [← hr]
  simpa only [List.append_assoc] using H

theorem never (b : Bool) (m : Machine) (hm : compatible (table b) m) : NeverHalts m :=
  never_of_growth (table b) family 24 (fun n => 4*n+21) (entry b) (by intro; omega) (growth b) m hm
#print axioms never
end BB6.Agent38Raw44B10LBSweeps

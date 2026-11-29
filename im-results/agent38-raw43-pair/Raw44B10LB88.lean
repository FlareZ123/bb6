import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LB88
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨false, true, 4⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 1⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, false, 1⟩)
  | 4, false => some (some ⟨false, true, 5⟩)
  | 4, true => some (some ⟨false, true, 0⟩)
  | 5, false => some (some ⟨false, false, 3⟩)
  | _, _ => none
abbrev P : List Bool := [true,true]
abbrev Zeros : List Bool := [false,false]
def family (n : Nat) : Z0 := ⟨1, [], [false,true,true] ++ rep P n ++ [true,true,true,false]⟩

theorem entry : run0 table 22 ⟨0,[],[]⟩ = some (family 0) := by
  decide

theorem startSweep (R : List Bool) :
    run0 table 5 ⟨1,[],[false,true,true]++R⟩ = some ⟨4,[true,false,true,true],R⟩ := by
  rfl

theorem oneRight (L R : List Bool) :
    run0 table 2 ⟨4,[true]++L,P++R⟩ = some ⟨4,[true]++Zeros++L,R⟩ := by
  rfl

theorem turn (L : List Bool) :
    run0 table 6 ⟨4,[true]++L,[true,true,true,false]⟩ =
      some ⟨3,[false,false,false,false,false]++L,[false]⟩ := by
  rfl

theorem startLeft (L : List Bool) :
    run0 table 5 ⟨3,[false,false,false,false,false]++L,[false]⟩ =
      some ⟨3,L,[true,true,true,true,true,false]⟩ := by
  rfl

theorem oneLeft (L R : List Bool) :
    run0 table 2 ⟨3,Zeros++L,R⟩ = some ⟨3,L,P++R⟩ := by
  rfl

theorem finish (R : List Bool) :
    run0 table 3 ⟨3,[false,true,true],R⟩ = some ⟨1,[],[false,true,true]++R⟩ := by
  rfl

theorem growth (n : Nat) :
    run0 table (4*n+19) (family n) = some (family (n+1)) := by
  have h1 := startSweep (rep P n ++ [true,true,true,false])
  have h2 := sweepR table 4 [true] [] P Zeros 2 (oneRight) n [false,true,true] [true,true,true,false]
  have h3 := turn (rep Zeros n ++ [false,true,true])
  have h4 := startLeft (rep Zeros n ++ [false,true,true])
  have h5 := sweepL table 3 [] [] Zeros P 2 (oneLeft) n [false,true,true] [true,true,true,true,true,false]
  have h6 := finish (rep P n ++ [true,true,true,true,true,false])
  simp only [List.nil_append, List.append_assoc] at h1 h2 h3 h4 h5 h6
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  unfold family
  rw [show 4*n+19 = 5+2*n+6+5+2*n+3 by omega]
  have hr : rep P n ++ [true,true,true,true,true,false] = rep P (n+1) ++ [true,true,true,false] := by
    rw [rep]
    calc
      _ = (rep P n ++ P) ++ [true,true,true,false] := by rw [List.append_assoc]; rfl
      _ = _ := by rw [rep_snoc]
  simp only [List.append_assoc]
  rw [← hr]
  simpa only [List.append_assoc] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 22 (fun n => 4*n+19) (entry) (by intro; omega) (growth) m hm
#print axioms never
end BB6.Agent38Raw44B10LB88

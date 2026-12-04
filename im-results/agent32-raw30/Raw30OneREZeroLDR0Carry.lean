import SweepPumping
namespace BB6.Agent32Raw30OneREZeroLDR0Carry
open BB6Coverage BB6Coverage.Agent31Pump
def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,false,3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | _,_ => none
def P : List Bool := [true,true,false,false]
def I : List Bool := [false,true,true,true]
def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
theorem scan (n : Nat) (R : List Bool) :
    run0 tab (4*n) (B [false] (rep P n ++ R)) =
       some (B (false :: rep I n) R) := by
  have H := sweepR tab 1 [false] [] P I 4 (by intro L R; rfl) n [] R
  simpa only [B,List.nil_append,List.append_nil,List.singleton_append] using H
theorem back (n : Nat) (R : List Bool) :
    run0 tab (4*n) (B ([true,true,true] ++ rep I n) R) =
       some (B [true,true,true] (rep P n ++ R)) := by
  have H := sweepL tab 1 [true,true,true] [] I P 4 (by intro L R; rfl) n [] R
  simpa only [B,List.nil_append,List.append_nil] using H
theorem finish (R : List Bool) :
    run0 tab 4 (B [true,true,true] R) = some (B [] (P ++ R)) := rfl
theorem bridgeA (L R : List Bool) :
    run0 tab 6 (B (false::L) ([true,true,false,true] ++ R)) =
       some (B ([true,true,true] ++ L) ([true,false] ++ R)) := rfl
theorem bridgeB (L R : List Bool) :
    run0 tab 6 (B (false::false::L) ([true,false] ++ R)) =
       some (B L (P ++ R)) := rfl
theorem blankEq (k : Nat) (R : List Bool) :
    run0 tab (k+1) (B [] R) = run0 tab (k+1) (B [false] R) := rfl
theorem carryA (n : Nat) (R : List Bool) :
    run0 tab (8*n+10) (B [] (rep P n ++ [true,true,false,true] ++ R)) =
       some (B [] (rep P (n+1) ++ [true,false] ++ R)) := by
  have h1 := scan n ([true,true,false,true] ++ R)
  have h2 := bridgeA (rep I n) R
  have h3 := back n ([true,false] ++ R)
  have h4 := finish (rep P n ++ ([true,false] ++ R))
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 4*n+6+4*n+4=8*n+9+1 by omega] at H
  rw [← blankEq] at H
  simpa only [rep,List.append_assoc,show 8*n+9+1=8*n+10 by omega] using H
theorem carryB (n : Nat) (R : List Bool) :
    run0 tab (8*n+6) (B [] (rep P n ++ [true,false] ++ R)) =
       some (B [] (rep P (n+1) ++ R)) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 := scan (n+1) ([true,false] ++ R)
    have h2 := bridgeB ([true,true,true] ++ rep I n) R
    have h3 := back n (P ++ R)
    have h4 := finish (rep P n ++ (P ++ R))
    change run0 tab (4*(n+1)) (B [false] (rep P (n+1) ++ ([true,false] ++ R))) =
        some (B (false::false::([true,true,true]++rep I n)) ([true,false] ++ R)) at h1
    have H := join0 (join0 (join0 h1 h2) h3) h4
    rw [show 4*(n+1)+6+4*n+4=8*(n+1)+5+1 by omega] at H
    rw [← blankEq] at H
    have hh : P ++ rep P n ++ (P ++ R) = rep P (n+1+1) ++ R := by
      simp only [rep,List.append_assoc]
      rw [← List.append_assoc (rep P n) P R,rep_snoc]
      simp only [List.append_assoc]
    rw [show 8*(n+1)+5+1=8*(n+1)+6 by omega] at H
    simp only [List.append_assoc] at H hh ⊢
    rw [hh] at H
    exact H
#print axioms carryA
#print axioms carryB
end BB6.Agent32Raw30OneREZeroLDR0Carry

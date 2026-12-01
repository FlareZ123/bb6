import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RE.M610
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none

abbrev Z : List Bool := [false,false]
abbrev O : List Bool := [true,true]

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,rep,ih]
    simp only [rep,List.append_assoc]

def frame (n : Nat) : Z0 :=
  ⟨0,[true,false,true],rep O (2*n+2)⟩

theorem first : run0 table 17 ⟨0,[],[]⟩ = some (frame 0) := by rfl

theorem rightCap (L R : List Bool) :
    run0 table 2 ⟨0,[true]++L,O++R⟩ =
    some ⟨0,[true]++Z++L,R⟩ := by rfl

theorem leftCap (L R : List Bool) :
    run0 table 2 ⟨3,Z++L,R⟩ = some ⟨3,L,O++R⟩ := by rfl

theorem turn (k : Nat) :
    run0 table 2 ⟨0,[true]++rep Z k++[false,true],[]⟩ =
    some ⟨3,rep Z (k+2)++[true],[]⟩ := by
  have h : rep Z k ++ [false,true] = false :: (rep Z k ++ [true]) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change false::false::(rep Z k ++ [false,true]) =
        false::false::false::(rep Z k ++ [true])
      exact congrArg (fun w : List Bool => false::false::w) ih
  change some (⟨3,false::false::false::(rep Z k++[false,true]),[]⟩ : Z0) =
    some ⟨3,false::false::false::false::(rep Z k++[true]),[]⟩
  rw [h]

theorem finish (k : Nat) :
    run0 table 8 ⟨3,[true],rep O (k+2)⟩ =
      some ⟨0,[true,false,true],rep O (k+2)⟩ := by
  simp only [rep]
  rfl

theorem growth (n : Nat) :
    run0 table (8*n+22) (frame n) = some (frame (n+1)) := by
  let k := 2*n+2
  have h1 := sweepR table 0 [true] [] O Z 2 rightCap k [false,true] []
  simp only [List.nil_append,List.append_nil] at h1
  have h2 := turn k
  have h3 := sweepL table 3 [] [] Z O 2 leftCap (k+2) [true] []
  simp only [List.nil_append,List.append_nil] at h3
  have h4 := finish k
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have hc : 2*k+2+2*(k+2)+8 = 8*n+22 := by dsimp [k]; omega
  rw [hc] at H
  have hk : k+2 = 2*(n+1)+2 := by dsimp [k]; omega
  rw [hk] at H
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 17 (fun n => 8*n+22) first (by intro n; omega) growth m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RE.M610

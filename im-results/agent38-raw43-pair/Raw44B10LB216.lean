import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LB216
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,true,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,4⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨true,false,1⟩)
  | 4, true => some (some ⟨true,true,0⟩)
  | 5, false => some (some ⟨true,false,3⟩)
  | 5, true => some (some ⟨false,true,4⟩)
  | _, _ => none
abbrev T : List Bool := [true,true,true]
abbrev U : List Bool := [true,false,true]
abbrev V : List Bool := [false,true,true]
abbrev five : List Bool := [true,true,true,true,true]

def core (m : Nat) : Z0 := ⟨0,[true,true,false,true,true,true],rep T m ++ five⟩
def family (n : Nat) : Z0 := core (2*n+6)

theorem entry : run0 table 482 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem rightOne (L R : List Bool) :
    run0 table 3 ⟨0,[true]++L,T++R⟩ = some ⟨0,[true]++U++L,R⟩ := by rfl

theorem turn1 (L : List Bool) :
    run0 table 7 ⟨0,[true]++L,five⟩ = some ⟨1,[false,true,true,false,true,true,false,true]++L,[]⟩ := by rfl

theorem firstLeft (L : List Bool) :
    run0 table 7 ⟨1,V++L,[]⟩ = some ⟨1,L,[false,false]++T⟩ := by rfl

theorem leftOne (L R : List Bool) :
    run0 table 7 ⟨1,V++L,[false,false]++R⟩ = some ⟨1,L,[false,false]++T++R⟩ := by rfl

theorem turn2 (R : List Bool) :
    run0 table 26 ⟨1,[false,true,true,true],[false,false]++T++R⟩ =
      some ⟨0,[true,true,false,true,true,true],five++R⟩ := by rfl

theorem cut (m : Nat) : [false,true] ++ rep U m = rep V m ++ [false,true] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rep,List.append_assoc]
    change V ++ ([false,true] ++ rep U m) = V ++ (rep V m ++ [false,true])
    rw [ih]

theorem rep_add (W : List Bool) (m n : Nat) : rep W (m+n) = rep W m ++ rep W n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,rep,ih,rep,List.append_assoc]

theorem onesComm (m : Nat) : five ++ rep T m = rep T m ++ five := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rep,List.append_assoc]
    change T ++ (five ++ rep T m) = T ++ (rep T m ++ five)
    rw [ih]

theorem middleWord (m : Nat) :
    [false,true,true,false,true,true,false,true] ++ rep U m ++ [true,false,true,true,true] =
      V ++ rep V (m+2) ++ [false,true,true,true] := by
  have h : [false,true,true,false,true,true,false,true] ++ rep U m =
      V ++ V ++ rep V m ++ [false,true] := by
    calc
      _ = V ++ V ++ ([false,true] ++ rep U m) := by simp only [List.append_assoc]; rfl
      _ = _ := by rw [cut]; simp only [List.append_assoc]
  rw [h,show m+2=(m+1)+1 by omega,rep_add V (m+1) 1]
  simp only [rep,List.append_assoc,List.append_nil]
  rfl

theorem coreGrowth (m : Nat) : run0 table (10*m+54) (core m) = some (core (m+2)) := by
  have h1 := sweepR table 0 [true] [] T U 3 rightOne m [true,false,true,true,true] five
  have h2 := turn1 (rep U m ++ [true,false,true,true,true])
  have h3 := firstLeft (rep V (m+2) ++ [false,true,true,true])
  have h4 := sweepL table 1 [] [false,false] V T 7 leftOne (m+2) [false,true,true,true] T
  have h5 := turn2 (rep T (m+2))
  simp only [List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have h12 := join0 h1 h2
  have hw := middleWord m
  simp only [List.append_assoc] at hw
  rw [hw] at h12
  have h123 := join0 h12 h3
  have h1234 := join0 h123 h4
  have hr := rep_snoc T (m+2)
  rw [hr] at h1234
  have H := join0 h1234 h5
  rw [onesComm] at H
  unfold core
  rw [show 10*m+54=3*m+7+7+7*(m+2)+26 by omega]
  exact H

theorem growth (n : Nat) : run0 table (20*n+114) (family n) = some (family (n+1)) := by
  unfold family
  rw [show 20*n+114 = 10*(2*n+6)+54 by omega,show 2*(n+1)+6=2*n+6+2 by omega]
  exact coreGrowth _

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 482 (fun n => 20*n+114) entry (by intro; omega) growth m hm
#print axioms never
end BB6.Agent38Raw44B10LB216

import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLBOneLDGrowth
open BB6Coverage BB6Coverage.Agent31Pump

-- 1RB0RF1RC1LD0RD1LB1LB0LE0LA1LA0RC---
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | _,_ => none

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def O (n : Nat) := rep [true,true] n
def P (n : Nat) := rep [false,true] n

def suffix (n : Nat) : List Bool := [true,false,true,false] ++ O (n+1) ++ [true,false,true,true]
def family (n : Nat) : Z0 := A [] ([false,false,true,false] ++ O (n+1) ++ suffix n)

theorem entry : run0 table 206 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem m1 (R : List Bool) :
    run0 table 18 (A [] (false::false::true::false::R)) =
      some (A [] (false::false::true::true::true::true::R)) := by rfl

theorem m2first (R : List Bool) :
    run0 table 10 (A [] (false::false::true::true::R)) =
      some (A [false,false,true] (false::false::R)) := by rfl

theorem m2 (L R : List Bool) :
    run0 table 10 (A (false::L) (false::false::true::true::R)) =
      some (A (false::false::true::L) (false::false::R)) := by rfl

theorem m3 (L R : List Bool) :
    run0 table 23 (A (false::false::true::false::true::L) (false::false::true::false::true::false::R)) =
      some (A (false::false::false::true::L) (false::false::true::true::true::true::false::R)) := by rfl

theorem m4 (L R : List Bool) :
    run0 table 9 (A (false::false::true::false::true::false::L) (false::false::false::R)) =
      some (A (false::true::false::true::false::L) (true::false::true::true::R)) := by rfl

theorem m5 (L R : List Bool) :
    run0 table 4 (A (false::true::false::L) (true::false::R)) =
      some (A (false::L) (true::false::true::false::R)) := by rfl

theorem m6 (L R : List Bool) :
    run0 table 9 (A (false::false::true::L) (true::false::R)) =
      some (A (false::false::L) (false::false::false::R)) := by rfl

theorem m7 (L R : List Bool) :
    run0 table 9 (A (false::false::false::true::L) (false::false::false::R)) =
      some (A (false::false::true::L) (true::false::true::true::R)) := by rfl

theorem m8 (R : List Bool) :
    run0 table 9 (A [false,false] (false::false::false::R)) =
      some (A [false] (true::false::true::true::R)) := by rfl

theorem m9 (R : List Bool) :
    run0 table 4 (A [false] (true::false::R)) =
      some (A [] (false::false::true::false::R)) := by rfl

theorem O_snoc (n : Nat) : O n ++ [true,true] = O (n+1) := by
  unfold O; rw [rep_snoc]; rfl

theorem P_snoc (n : Nat) : P n ++ [false,true] = P (n+1) := by
  unfold P; rw [rep_snoc]; rfl

theorem forward (n : Nat) :
    run0 table (18+10+10*(n+2)) (family n) =
      some (A (false::P (n+3)) (false::false::suffix n)) := by
  have h1 := m1 (O (n+1) ++ suffix n)
  have h2 := m2first (O (n+2) ++ suffix n)
  have h12 := join0 h1 h2
  have hs := sweepR table 0 [false] [false,false] [true,true] [false,true] 10
    (by intro L R; rfl) (n+2) [false,true] (suffix n)
  change run0 table (10*(n+2)) (A [false,false,true] ([false,false] ++ O (n+2) ++ suffix n)) =
    some (A ([false] ++ P (n+2) ++ [false,true]) (false::false::suffix n)) at hs
  rw [List.append_assoc [false] (P (n+2)) [false,true],P_snoc] at hs
  have h := join0 h12 hs
  simpa only [family,List.cons_append,List.nil_append] using h

theorem drain (n : Nat) (R : List Bool) :
    run0 table (18*n) (A (false::P n) (true::false::R)) =
      some (A [false] (true::false::(O n ++ R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := m6 (P n) R
    cases n with
    | zero =>
      have h := join0 h1 (m8 R)
      exact h
    | succ n =>
      have h2 := m7 (P n) R
      have h12 := join0 h1 h2
      have h := join0 h12 (ih (true::true::R))
      rw [show 18*(n+1+1)=9+9+18*(n+1) by omega]
      have ho : O (n+1) ++ true::true::R = O (n+1+1) ++ R := by
        change O (n+1) ++ ([true,true] ++ R) = _
        rw [← List.append_assoc, O_snoc]
      rw [ho] at h
      exact h

theorem middle (L R : List Bool) :
    run0 table 60 (A (false::false::true::false::true::L)
      (false::false::true::false::true::false::R)) =
      some (A (false::false::true::L)
        (true::false::true::false::true::false::true::true::R)) := by rfl

theorem growth (n : Nat) :
    run0 table (148+28*n) (family n) = some (family (n+1)) := by
  let U := O (n+1) ++ [true,false,true,true]
  have h1 := forward n
  have h2 := middle (P (n+1)) U
  have h12 := join0 h1 h2
  have h3 := drain (n+2) (true::false::true::false::true::true::U)
  have h123 := join0 h12 h3
  have h4 := m9 (O (n+2) ++ true::false::true::false::true::true::U)
  have h := join0 h123 h4
  rw [show 18+10+10*(n+2)+60+18*(n+2)+4=148+28*n by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 206 (fun n => 148+28*n) entry
    (by intro n; omega) growth m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneLBOneLDGrowth

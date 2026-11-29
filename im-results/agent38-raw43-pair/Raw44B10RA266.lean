import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent38Raw44B10RA266
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- Exact literal: 1RB0RD_1RC0RA_0RD0RE_1LD1LB_1LA1LF_0LE---
   Z0.l includes the scanned bit; Z0.r excludes it. F1 is absent.
   This source is an uncompiled proof candidate; see Raw44-266.md. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev TT : List Bool := [true,true]
def o (n : Nat) := rep [true] n

theorem rep_add' (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem ones_add (a b : Nat) : o a ++ o b = o (a+b) :=
  (rep_add' [true] a b).symm

theorem pair_ones (n : Nat) : rep TT n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep TT (n+1) = TT ++ rep TT n := rfl
      _ = o 2 ++ o (2*n) := by rw [ih]; rfl
      _ = o (2*(n+1)) := by rw [ones_add]; congr 1; omega

theorem rotword (j : Nat) : rep X (j+1) = [false]++rep Y j++[true] := by
  calc
    rep X (j+1) = rep X j ++ X := (rep_snoc X j).symm
    _ = (rep X j ++ [false]) ++ [true] := by simp only [List.append_assoc]; rfl
    _ = _ := by rw [← rotate false [true] j]; rfl

def stage (n : Nat) : Z0 := ⟨4,[],[false]++rep Y n++[true]⟩
def body (j m : Nat) : Z0 := ⟨4,[],[false]++rep Y j++o (3*m+1)⟩

-- Exact finite computations with arbitrary unmodified list tails.
theorem begin (R : List Bool) :
    run0 table 3 ⟨4,[],[false]++R⟩ = some ⟨0,[false,false,true],R⟩ := rfl
theorem pairA (L R : List Bool) :
    run0 table 2 ⟨0,[false]++L,Y++R⟩ = some ⟨0,[false]++X++L,R⟩ := rfl
theorem endA (L : List Bool) :
    run0 table 2 ⟨0,[false]++L,[true]⟩ = some ⟨0,[false]++X++L,[]⟩ := rfl
theorem turn15 (L : List Bool) :
    run0 table 15 ⟨0,[false,false,true]++L,[]⟩ =
      some ⟨4,[false,true]++L,[false,true,false,true]⟩ := rfl
theorem left22 (L R : List Bool) :
    run0 table 22 ⟨4,[false,true]++X++L,[false,true,false,true]++R⟩ =
      some ⟨4,[false,true]++L,[false,true,false,true]++TT++R⟩ := rfl
theorem last22 (R : List Bool) :
    run0 table 22 ⟨4,[false,true],[false,true,false,true]++R⟩ =
      some ⟨4,[],[false,true,false,true]++TT++R⟩ := rfl
theorem turn6 (L R : List Bool) :
    run0 table 6 ⟨0,[false]++L,[true,true,true,true]++R⟩ =
      some ⟨4,[true]++X++X++L,R⟩ := rfl
theorem pairE (L R : List Bool) :
    run0 table 2 ⟨4,[true]++X++L,R⟩ = some ⟨4,[true]++L,X++R⟩ := rfl
theorem endE (R : List Bool) :
    run0 table 2 ⟨4,[true],R⟩ = some ⟨4,[],X++R⟩ := rfl

theorem right_sweep (j : Nat) (R : List Bool) :
    run0 table (2*j) ⟨0,[false,false,true],rep Y j++R⟩ =
      some ⟨0,[false]++rep X (j+1),R⟩ := by
  have h := sweepR table 0 [false] [] Y X 2 pairA j X R
  simpa only [List.nil_append,List.append_assoc,rep_snoc X j] using h

theorem prep (n : Nat) :
    run0 table (2*n+20) (stage n) =
      some ⟨4,[false,true]++rep X (n+1),[false,true,false,true]⟩ := by
  have h1 := begin (rep Y n++[true])
  have h2 := right_sweep n [true]
  have h3 := endA (rep X (n+1))
  have h4 := turn15 (rep X (n+1))
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 2*n+20=3+2*n+2+15 by omega]
  simpa only [stage,List.append_assoc] using H

theorem phase1 (n : Nat) :
    run0 table (24*n+64) (stage n) =
      some ⟨4,[],[false]++Y++o (2*n+5)⟩ := by
  have h1 := prep n
  have h2 := sweepL table 4 [false,true] [false,true,false,true] X TT 22
    left22 (n+1) [] []
  simp only [List.append_nil] at h2
  have h3 := last22 (rep TT (n+1))
  have H := join0 (join0 h1 h2) h3
  rw [show 24*n+64=2*n+20+22*(n+1)+22 by omega]
  have hr : [false,true,false,true]++TT++rep TT (n+1) =
      [false]++Y++o (2*n+5) := by
    rw [pair_ones]
    change [false,true,false]++(o 3++o (2*(n+1))) =
      [false,true,false]++o (2*n+5)
    rw [ones_add,show 3+2*(n+1)=2*n+5 by omega]
  rw [hr] at H
  exact H

theorem phase2_step (j m : Nat) :
    run0 table (4*j+17) (body j (m+1)) = some (body (j+3) m) := by
  let R := o (3*m)
  let S := [true,true,true,true]++R
  have h1 := begin (rep Y j++S)
  have h2 := right_sweep j S
  have h3 := turn6 (rep X (j+1)) R
  have h4 := sweepL table 4 [true] [] X X 2 pairE (j+3) [] R
  simp only [List.nil_append,List.append_nil] at h4
  have h5 := endE (rep X (j+3)++R)
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have hs : S = o (3*(m+1)+1) := by
    change o 4++o (3*m) = _
    rw [ones_add,show 4+3*m=3*(m+1)+1 by omega]
  have hr : X++(rep X (j+3)++R) =
      [false]++rep Y (j+3)++o (3*m+1) := by
    change rep X (j+4)++R = _
    rw [rotword (j+3)]
    simp only [List.append_assoc]
    change [false]++(rep Y (j+3)++(o 1++o (3*m))) = _
    rw [ones_add,show 1+3*m=3*m+1 by omega]
    simp only [List.append_assoc]
  rw [show 4*j+17=3+2*j+6+2*(j+3)+2 by omega]
  change run0 table _ ⟨4,[],[false]++rep Y j++o (3*(m+1)+1)⟩ =
      some ⟨4,[],[false]++rep Y (j+3)++o (3*m+1)⟩
  rw [← hs]
  simpa only [List.append_assoc,hr] using H

def loopClock (j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 4*j+17+loopClock (j+3) m

theorem loop (j m : Nat) :
    run0 table (loopClock j m) (body j m) = some (body (j+3*m) 0) := by
  induction m generalizing j with
  | zero => simp [loopClock,run0]
  | succ m ih =>
    have H := join0 (phase2_step j m) (ih (j+3))
    simpa only [loopClock,show j+3+3*m=j+3*(m+1) by omega] using H

theorem body_zero (j : Nat) : body j 0 = stage j := rfl

def clock (k : Nat) := 24*(3*k+1)+64+loopClock 1 (2*k+2)

theorem growth (k : Nat) :
    run0 table (clock k) (stage (3*k+1)) =
      some (stage (3*(2*k+2)+1)) := by
  have h := phase1 (3*k+1)
  have h' : run0 table (24*(3*k+1)+64) (stage (3*k+1)) =
      some (body 1 (2*k+2)) := by
    unfold body
    rw [show 3*(2*k+2)+1=2*(3*k+1)+5 by omega]
    exact h
  have H := join0 h' (loop 1 (2*k+2))
  rw [body_zero,show 1+3*(2*k+2)=3*(2*k+2)+1 by omega] at H
  exact H

def parameter : Nat → Nat
  | 0 => 0
  | k+1 => 2*parameter k+2

theorem entry : run0 table 15 ⟨0,[],[]⟩ = some (stage 1) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun k => stage (3*parameter k+1)) 15
    (fun k => clock (parameter k)) entry
    (by intro k; unfold clock; omega)
    (by intro k; exact growth (parameter k)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10RA266

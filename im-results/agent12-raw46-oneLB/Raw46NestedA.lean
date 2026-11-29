import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace BB6.Agent12Raw46Nested
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

namespace Enter

theorem phase0 (n : Nat) : run0 table 1 ⟨0,[],([true,true,true,true,true]) ++ (rep [true,true,true] (n))⟩ = some ⟨1,([true,true]),([true,true,true,true]) ++ (rep [true,true,true] (n))⟩ := by rfl

theorem local1 (L R : List Bool) : run0 table 3 ⟨1,([true]) ++ (L),([true,true,true,true]) ++ ([true,true,true]) ++ (R)⟩ = some ⟨1,([true]) ++ ([false,true,false]) ++ (L),([true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase1 (n : Nat) : run0 table (3*n) ⟨1,([true,true]),([true,true,true,true]) ++ (rep [true,true,true] (n))⟩ = some ⟨1,([true]) ++ (rep [false,true,false] (n)) ++ ([true]),([true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [true] [true,true,true,true] [true,true,true] [false,true,false] 3 local1 n (([true])) ([])

theorem phase2 (n : Nat) : run0 table 12 ⟨1,([true]) ++ (rep [false,true,false] (n)) ++ ([true]),([true,true,true,true])⟩ = some ⟨1,([false,false,true,false,true,true,false]) ++ (rep [false,true,false] (n)) ++ ([true]),[]⟩ := by rfl

theorem finalL (n : Nat) : ([false,false,true,false,true,true,false]) ++ (rep [false,true,false] (n)) ++ ([true]) = ([false,false,true,false,true,true]) ++ (rep [false,false,true] (n)) ++ ([false,true]) := by
  calc
    _ = ([false,false,true,false,true,true]) ++ (rep [false,false,true] (n)) ++ ([false,true]) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using moveCut (([false,false,true,false,true,true])) (([true])) [false,true] false n

theorem finalR (n : Nat) : ([] : List Bool) = [] := by
  rfl

theorem epoch (n : Nat) : run0 table (13+3*n) ⟨0,[],([true,true,true,true,true]) ++ (rep [true,true,true] (n))⟩ = some ⟨1,([false,false,true,false,true,true]) ++ (rep [false,false,true] (n)) ++ ([false,true]),[]⟩ := by
  have H := (join0 (join0 (phase0 n) (phase1 n)) (phase2 n))
  rw [finalL n] at H
  rw [show 1+3*n+12=13+3*n by omega] at H
  exact H

end Enter

namespace Transfer

theorem phase0 (n : Nat) (T : List Bool) : run0 table 6 ⟨1,([false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true,false,false,true]) ++ (T),[]⟩ = some ⟨3,([false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true,false,false,true]) ++ (T),([true,true])⟩ := by rfl

theorem local1 (L R : List Bool) : run0 table 5 ⟨3,([false,false,true]) ++ ([false,false,true]) ++ (L),(R)⟩ = some ⟨3,([false,false,true]) ++ (L),([true,true,true]) ++ (R)⟩ := by rfl

theorem phase1 (n : Nat) (T : List Bool) : run0 table (5*n) ⟨3,([false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true,false,false,true]) ++ (T),([true,true])⟩ = some ⟨3,([false,false,true,false,true,true,false,false,true]) ++ (T),(rep [true,true,true] (n)) ++ ([true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 3 [false,false,true] [] [false,false,true] [true,true,true] 5 local1 n (([false,true,true,false,false,true]) ++ (T)) (([true,true]))

theorem phase2 (n : Nat) (T : List Bool) : run0 table 16 ⟨3,([false,false,true,false,true,true,false,false,true]) ++ (T),(rep [true,true,true] (n)) ++ ([true,true])⟩ = some ⟨1,([true,true,true]) ++ (T),([true,true,true,true,true,true]) ++ (rep [true,true,true] (n)) ++ ([true,true])⟩ := by rfl

theorem local3 (L R : List Bool) : run0 table 3 ⟨1,([true]) ++ (L),([true,true,true,true,true,true]) ++ ([true,true,true]) ++ (R)⟩ = some ⟨1,([true]) ++ ([false,true,false]) ++ (L),([true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase3 (n : Nat) (T : List Bool) : run0 table (3*n) ⟨1,([true,true,true]) ++ (T),([true,true,true,true,true,true]) ++ (rep [true,true,true] (n)) ++ ([true,true])⟩ = some ⟨1,([true]) ++ (rep [false,true,false] (n)) ++ ([true,true]) ++ (T),([true,true,true,true,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [true] [true,true,true,true,true,true] [true,true,true] [false,true,false] 3 local3 n (([true,true]) ++ (T)) (([true,true]))

theorem phase4 (n : Nat) (T : List Bool) : run0 table 9 ⟨1,([true]) ++ (rep [false,true,false] (n)) ++ ([true,true]) ++ (T),([true,true,true,true,true,true,true,true])⟩ = some ⟨1,([false,false,true,false,false,true,false,false,true,false]) ++ (rep [false,true,false] (n)) ++ ([true,true]) ++ (T),[]⟩ := by rfl

theorem finalL (n : Nat) (T : List Bool) : ([false,false,true,false,false,true,false,false,true,false]) ++ (rep [false,true,false] (n)) ++ ([true,true]) ++ (T) = ([false,false,true,false,false,true,false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true]) ++ (T) := by
  calc
    _ = ([false,false,true,false,false,true,false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true]) ++ (T) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using moveCut (([false,false,true,false,false,true,false,false,true])) (([true,true]) ++ (T)) [false,true] false n

theorem finalR (n : Nat) (T : List Bool) : ([] : List Bool) = [] := by
  rfl

theorem epoch (n : Nat) (T : List Bool) : run0 table (31+8*n) ⟨1,([false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true,false,false,true]) ++ (T),[]⟩ = some ⟨1,([false,false,true,false,false,true,false,false,true]) ++ (rep [false,false,true] (n)) ++ ([false,true,true]) ++ (T),[]⟩ := by
  have H := (join0 (join0 (join0 (join0 (phase0 n T) (phase1 n T)) (phase2 n T)) (phase3 n T)) (phase4 n T))
  rw [finalL n T] at H
  rw [show 6+5*n+16+3*n+9=31+8*n by omega] at H
  exact H

end Transfer

namespace Reset

theorem phase0 (n : Nat) : run0 table 6 ⟨1,([false,false,true]) ++ (rep [false,false,true,false,false,true] (n)) ++ ([false,true,true,false,true]),[]⟩ = some ⟨3,([false,false,true]) ++ (rep [false,false,true,false,false,true] (n)) ++ ([false,true,true,false,true]),([true,true])⟩ := by rfl

theorem local1 (L R : List Bool) : run0 table 10 ⟨3,([false,false,true]) ++ ([false,false,true,false,false,true]) ++ (L),(R)⟩ = some ⟨3,([false,false,true]) ++ (L),([true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase1 (n : Nat) : run0 table (10*n) ⟨3,([false,false,true]) ++ (rep [false,false,true,false,false,true] (n)) ++ ([false,true,true,false,true]),([true,true])⟩ = some ⟨3,([false,false,true,false,true,true,false,true]),(rep [true,true,true,true,true,true] (n)) ++ ([true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 3 [false,false,true] [] [false,false,true,false,false,true] [true,true,true,true,true,true] 10 local1 n (([false,true,true,false,true])) (([true,true]))

theorem phase2 (n : Nat) : run0 table 17 ⟨3,([false,false,true,false,true,true,false,true]),(rep [true,true,true,true,true,true] (n)) ++ ([true,true])⟩ = some ⟨0,[],([true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n)) ++ ([true,true])⟩ := by rfl

theorem finalL (n : Nat) : ([] : List Bool) = [] := by
  rfl

theorem finalR (n : Nat) : ([true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n)) ++ ([true,true]) = ([true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n)) := by
  calc
    _ = ([true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n)) ++ ([true]) := by symm; simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using moveCut (([true,true,true,true,true,true,true,true,true])) (([true])) [true,true,true,true,true] true n
    _ = ([true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n)) := by symm; simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using moveCut (([true,true,true,true,true,true,true,true,true,true])) ([]) [true,true,true,true,true] true n

theorem epoch (n : Nat) : run0 table (23+10*n) ⟨1,([false,false,true]) ++ (rep [false,false,true,false,false,true] (n)) ++ ([false,true,true,false,true]),[]⟩ = some ⟨0,[],([true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true] (n))⟩ := by
  have H := (join0 (join0 (phase0 n) (phase1 n)) (phase2 n))
  rw [finalR n] at H
  rw [show 6+10*n+17=23+10*n by omega] at H
  exact H

end Reset

def x : List Bool := [false,false,true]
def y : List Bool := [true,true,true]
def A (j : Nat) : Z0 := ⟨0,[],[true,true,true,true,true] ++ rep y j⟩
def B (n j : Nat) : Z0 := ⟨1,x ++ rep x n ++ [false,true,true] ++ rep x j ++ [false,true],[]⟩

theorem rep_double (P : List Bool) (n : Nat) : rep (P++P) n = rep P (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show 2*(n+1)=2*n+2 by omega]
    simp only [rep,List.append_assoc]

theorem enter (j : Nat) : run0 table (13+3*j) (A j) = some (B 0 j) := by
  simpa [A,B,x,y,rep] using Enter.epoch j

theorem transfer (n j : Nat) : run0 table (31+8*n) (B n (j+1)) = some (B (n+2) j) := by
  simpa only [B,x,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
    Transfer.epoch n (rep x j ++ [false,true])

theorem reset (j : Nat) : run0 table (23+10*j) (B (2*j) 0) = some (A (2*j+2)) := by
  have hx : rep [false,false,true,false,false,true] j = rep x (2*j) := rep_double x j
  have hy : rep [true,true,true,true,true,true] j = rep y (2*j) := rep_double y j
  have H := Reset.epoch j
  rw [hx,hy] at H
  simpa only [A,B,x,y,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using H

def countCost (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 31+8*n+countCost (n+2) j

theorem countdown (n j : Nat) : run0 table (countCost n j) (B n j) = some (B (n+2*j) 0) := by
  induction j generalizing n with
  | zero => simp [countCost,run0]
  | succ j ih =>
    have H := join0 (transfer n j) (ih (n+2))
    simpa only [countCost,show n+2+2*j=n+2*(j+1) by omega] using H

def epochCost (j : Nat) : Nat := 13+3*j+countCost 0 j+(23+10*j)

theorem epoch (j : Nat) : run0 table (epochCost j) (A j) = some (A (2*j+2)) := by
  have H := countdown 0 j
  simp only [Nat.zero_add] at H
  exact join0 (join0 (enter j) H) (reset j)

def idx : Nat → Nat
  | 0 => 0
  | k+1 => 2*idx k+2

theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (A 0) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun k => A (idx k)) 14 (fun k => epochCost (idx k)) entry
    (by intro k; unfold epochCost; omega) (fun k => epoch (idx k)) m hm

#print axioms epoch
#print axioms never
end BB6.Agent12Raw46Nested

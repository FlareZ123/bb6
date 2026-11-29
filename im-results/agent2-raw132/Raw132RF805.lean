import SweepPumping

set_option maxRecDepth 100000

set_option maxHeartbeats 0

namespace BB6.Agent2Raw132RF805

open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with

  | 0,false => some (some ⟨true,true,1⟩)

  | 0,true => some (some ⟨false,false,4⟩)

  | 1,false => some (some ⟨true,true,2⟩)

  | 2,false => some (some ⟨false,true,3⟩)

  | 2,true => some (some ⟨true,true,4⟩)

  | 3,false => some (some ⟨false,true,4⟩)

  | 3,true => some (some ⟨true,false,5⟩)

  | 4,false => some (some ⟨true,false,3⟩)

  | 4,true => some (some ⟨false,true,5⟩)

  | 5,false => some (some ⟨true,false,1⟩)

  | 5,true => some (some ⟨false,false,0⟩)

  | _,_ => none

def family (n : Nat) : Z0 := ⟨0,([true]),([false,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩

theorem first : run0 table 53 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem phase0 (n : Nat) : run0 table 9 ⟨0,([true]),([false,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ = some ⟨5,([true,false]),([true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ := by rfl

theorem local1 (L R : List Bool) : run0 table 20 ⟨5,([true,false]) ++ (L),([true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ = some ⟨5,([true,false]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase1 (n : Nat) : run0 table (20*n) ⟨5,([true,false]),([true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ = some ⟨5,([true,false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n),([true,true,true,true,true,true,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 5 [true,false] [true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 20 local1 n [] []

theorem phase2 (n : Nat) : run0 table 19 ⟨5,([true,false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n),([true,true,true,true,true,true,true,true,true,true])⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n),[]⟩ := by rfl

theorem local3 (L R : List Bool) : run0 table 48 ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),(R)⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase3 (n : Nat) : run0 table (48*n) ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n),[]⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]),(rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 4 [false,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 48 local3 n [] []

theorem phase4 (n : Nat) : run0 table 44 ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true]),(rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ = some ⟨1,([false,true]),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ := by rfl

theorem local5 (L R : List Bool) : run0 table 20 ⟨1,([false]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ = some ⟨1,([false]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase5 (n : Nat) : run0 table (20*n) ⟨1,([false,true]),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n)⟩ = some ⟨1,([false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [false] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 20 local5 n [true] []

theorem phase6 (n : Nat) : run0 table 51 ⟨1,([false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true])⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([false,false,true,true,true,true])⟩ := by rfl

theorem local7 (L R : List Bool) : run0 table 48 ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),(R)⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase7 (n : Nat) : run0 table (48*n) ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([false,false,true,true,true,true])⟩ = some ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),(rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([false,false,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 4 [false,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 48 local7 n [true] [false,false,true,true,true,true]

theorem phase8 (n : Nat) : run0 table 52 ⟨4,([false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),(rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([false,false,true,true,true,true])⟩ = some ⟨1,([false,true]),([true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([false,false,true,true,true,true])⟩ := by rfl

theorem local9 (L R : List Bool) : run0 table 20 ⟨1,([false]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ = some ⟨1,([false]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase9 (n : Nat) : run0 table (20*n) ⟨1,([false,true]),([true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([false,false,true,true,true,true])⟩ = some ⟨1,([false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [false] [true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 20 local9 n [true] [false,false,true,true,true,true]

theorem phase10 (n : Nat) : run0 table 22 ⟨1,([false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true])⟩ = some ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([false,false,true,true,true,true])⟩ := by rfl

theorem local11 (L R : List Bool) : run0 table 48 ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([false,false]) ++ (R)⟩ = some ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (L),([false,false]) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase11 (n : Nat) : run0 table (48*n) ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true]),([false,false,true,true,true,true])⟩ = some ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),([false,false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 4 [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [false,false] [true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true,true,true,true,true,true,true] 48 local11 n [true] [true,true,true,true]

theorem phase12 (n : Nat) : run0 table 63 ⟨4,([true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),([false,false]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true,true,true,true])⟩ = some ⟨0,([true]),([false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true,true,true,true,true,true,true,true,true,true] n) ++ ([true,true,true,true])⟩ := by rfl

theorem comm4 (n : Nat) :
    rep [true,true,true,true,true,true,true,true,true,true,true,true] n ++ [true,true,true,true] =
      [true,true,true,true] ++ rep [true,true,true,true,true,true,true,true,true,true,true,true] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, List.append_assoc, ih]
    rfl

theorem growth (n : Nat) : run0 table (260+204*n) (family n) = some (family (n+1)) := by

  have H := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (phase0 n) (phase1 n)) (phase2 n)) (phase3 n)) (phase4 n)) (phase5 n)) (phase6 n)) (phase7 n)) (phase8 n)) (phase9 n)) (phase10 n)) (phase11 n)) (phase12 n))

  rw [show 9+20*n+19+48*n+44+20*n+51+48*n+52+20*n+22+48*n+63 = 260+204*n by omega] at H

  simpa only [family,rep,List.append_assoc,comm4,List.cons_append,List.nil_append,List.append_nil] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 53 (fun n => 260+204*n) first (by intro n; omega) growth m hm

#print axioms growth

#print axioms never

end BB6.Agent2Raw132RF805

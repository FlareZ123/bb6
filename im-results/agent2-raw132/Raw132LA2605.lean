import SweepPumping

set_option maxRecDepth 100000

set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LA2605

open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with

  | 0,false => some (some ⟨true,true,1⟩)

  | 0,true => some (some ⟨false,false,0⟩)

  | 1,false => some (some ⟨true,true,2⟩)

  | 1,true => some (some ⟨true,false,4⟩)

  | 2,false => some (some ⟨false,true,3⟩)

  | 2,true => some (some ⟨false,true,5⟩)

  | 3,false => some (some ⟨false,true,4⟩)

  | 3,true => some (some ⟨true,true,5⟩)

  | 4,false => some (some ⟨true,false,3⟩)

  | 4,true => some (some ⟨true,false,0⟩)

  | 5,true => some (some ⟨false,true,0⟩)

  | _,_ => none

def family (n : Nat) : Z0 := ⟨0,[],([false,false,false,false,true,true,true]) ++ (rep [false,true,true,true,true,true,true] n) ++ ([false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩

theorem first : run0 table 186 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem phase0 (n : Nat) : run0 table 16 ⟨0,[],([false,false,false,false,true,true,true]) ++ (rep [false,true,true,true,true,true,true] n) ++ ([false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ = some ⟨1,([false,true]),([false,true,true,true,true,true,true]) ++ (rep [false,true,true,true,true,true,true] n) ++ ([false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ := by rfl

theorem local1 (L R : List Bool) : run0 table 11 ⟨1,([false]) ++ (L),([false,true,true,true,true,true,true]) ++ ([false,true,true,true,true,true,true]) ++ (R)⟩ = some ⟨1,([false]) ++ ([true,false,true,true,true,false,true]) ++ (L),([false,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase1 (n : Nat) : run0 table (11*n) ⟨1,([false,true]),([false,true,true,true,true,true,true]) ++ (rep [false,true,true,true,true,true,true] n) ++ ([false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ = some ⟨1,([false]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 1 [false] [false,true,true,true,true,true,true] [false,true,true,true,true,true,true] [true,false,true,true,true,false,true] 11 local1 n (([true])) (([false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n))

theorem phase2 (n : Nat) : run0 table 14 ⟨1,([false]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ = some ⟨5,([true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ := by rfl

theorem local3 (L R : List Bool) : run0 table 5 ⟨5,([true]) ++ (L),([true,true,true,true,true,true,true,true,true]) ++ ([true,true,true]) ++ (R)⟩ = some ⟨5,([true]) ++ ([false,true,true]) ++ (L),([true,true,true,true,true,true,true,true,true]) ++ (R)⟩ := by rfl

theorem phase3 (n : Nat) : run0 table (5*n) ⟨5,([true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n)⟩ = some ⟨5,([true]) ++ (rep [false,true,true] n) ++ ([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepR table 5 [true] [true,true,true,true,true,true,true,true,true] [true,true,true] [false,true,true] 5 local3 n (([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true])) ([])

theorem phase4 (n : Nat) : run0 table 56 ⟨5,([true]) ++ (rep [false,true,true] n) ++ ([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true])⟩ = some ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true]) ++ (rep [false,true,true] n) ++ ([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true])⟩ := by rfl

theorem local5 (L R : List Bool) : run0 table 17 ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true]) ++ ([false,true,true]) ++ (L),([true]) ++ (R)⟩ = some ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true]) ++ (L),([true]) ++ ([true,true,true]) ++ (R)⟩ := by rfl

theorem phase5 (n : Nat) : run0 table (17*n) ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true]) ++ (rep [false,true,true] n) ++ ([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true])⟩ = some ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 3 [false,false,true,true,true,true,false,true,true,false,true,true,false,true,true] [true] [false,true,true] [true,true,true] 17 local5 n (([true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true])) (([true,true]))

theorem phase6 (n : Nat) : run0 table 59 ⟨3,([false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ = some ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ := by rfl

theorem local7 (L R : List Bool) : run0 table 35 ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true]) ++ ([true,false,true,true,true,false,true]) ++ (L),(R)⟩ = some ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true]) ++ (L),([true,true,true,true,true,true,false]) ++ (R)⟩ := by rfl

theorem phase7 (n : Nat) : run0 table (35*n) ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true]) ++ (rep [true,false,true,true,true,false,true] n) ++ ([true]),([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ = some ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true,true]),(rep [true,true,true,true,true,true,false] n) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using sweepL table 0 [true,true,true,true,true,false,true,true,false,true,true,true,false,true] [] [true,false,true,true,true,false,true] [true,true,true,true,true,true,false] 35 local7 n (([true])) (([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true]))

theorem phase8 (n : Nat) : run0 table 57 ⟨0,([true,true,true,true,true,false,true,true,false,true,true,true,false,true,true]),(rep [true,true,true,true,true,true,false] n) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ = some ⟨0,[],([false,false,false,false,true,true,true,false,true,true,true,true,true,true,false]) ++ (rep [true,true,true,true,true,true,false] n) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true])⟩ := by rfl

theorem comm2 (n : Nat) : rep [true,true,true] n ++ [true,true] = [true,true] ++ rep [true,true,true] n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,List.append_assoc,ih]; rfl

theorem finalR (n : Nat) : ([false,false,false,false,true,true,true,false,true,true,true,true,true,true,false]) ++ (rep [true,true,true,true,true,true,false] n) ++ ([true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) ++ ([true,true]) = ([false,false,false,false,true,true,true,false,true,true,true,true,true,true]) ++ (rep [false,true,true,true,true,true,true] n) ++ ([false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) ++ (rep [true,true,true] n) := by
  have h := rotate false [true,true,true,true,true,true] n
  have h' := congrArg (fun w : List Bool => [false,false,false,false,true,true,true,false,true,true,true,true,true,true] ++ w ++ [true,true,true,true,true,true,true,true,true,true,true,true] ++ (rep [true,true,true] n ++ [true,true])) h
  -- The two trailing ones commute with the repeated triple.
  simpa only [List.append_assoc,comm2 n,List.cons_append,List.nil_append,List.append_nil] using h' 

theorem growth (n : Nat) : run0 table (202+68*n) (family n) = some (family (n+1)) := by

  have H := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (phase0 n) (phase1 n)) (phase2 n)) (phase3 n)) (phase4 n)) (phase5 n)) (phase6 n)) (phase7 n)) (phase8 n))

  rw [show 16+11*n+14+5*n+56+17*n+59+35*n+57 = 202+68*n by omega, finalR n] at H

  simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 186 (fun n => 202+68*n) first (by intro n; omega) growth m hm

#print axioms growth

#print axioms never

end BB6.Agent2Raw132LA2605

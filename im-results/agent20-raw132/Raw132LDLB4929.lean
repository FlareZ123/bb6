import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDLB4929
open BB6Coverage BB6Coverage.Agent31Pump

/-- Raw132 E0=1LD/E1=1LB residual 4929, D1 remains unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,4⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,5⟩)
  | 3, false => some (some ⟨false,true,4⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨true,false,1⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨true,true,2⟩)
  | _, _ => none

def P (n : Nat) (T : List Bool) : Z0 := ⟨1, [], [false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩
def Q (n : Nat) (T : List Bool) : Z0 := ⟨1, [], [false,false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩
def family (n : Nat) : Z0 := P n (rep [false,true,true,true] n)

theorem first : run0 table 428 ⟨0,[],[]⟩ = some (family 0) := by rfl

/-- One rightward transfer converts two zeros into two ones. -/
theorem rightPair (L R : List Bool) :
    run0 table 26 ⟨2, [true,true,true,true,false] ++ L, [false,false] ++ R⟩ =
      some ⟨2, [true,true,true,true,false] ++ [true,true] ++ L, R⟩ := by rfl

/-- One leftward transfer converts two ones into two zeros. -/
theorem leftPair (L R : List Bool) :
    run0 table 2 ⟨1, [true,true] ++ L, R⟩ =
      some ⟨1, L, [false,false] ++ R⟩ := by rfl

theorem commute3 (n : Nat) :
    rep [false,false] n ++ [false,false,false] = [false,false,false] ++ rep [false,false] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, List.append_assoc, ih] <;> rfl

theorem pq0 (n : Nat) (T : List Bool) : run0 table 128 ⟨1, [], [false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨2, [true,true,true,true,false,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩ := by rfl
theorem pq1 (n : Nat) (T : List Bool) : run0 table (26*n) ⟨2, [true,true,true,true,false,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨2, [true,true,true,true,false] ++ rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
    sweepR table 2 [true,true,true,true,false] [] [false,false] [true,true] 26 rightPair n [true,true,true,true,true,true,true,true,true,true] ([true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T)
theorem pq2 (n : Nat) (T : List Bool) : run0 table 51 ⟨2, [true,true,true,true,false] ++ rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨1, rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true], [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ := by rfl
theorem pq3 (n : Nat) (T : List Bool) : run0 table (2*n) ⟨1, rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true], [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨1, [true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
    sweepL table 1 [] [] [true,true] [false,false] 2 leftPair n [true,true,true,true,true,true,true,true,true,true] ([false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)
theorem pq4 (n : Nat) (T : List Bool) : run0 table 10 ⟨1, [true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨1, [], [false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ := by rfl

theorem qp0 (n : Nat) (T : List Bool) : run0 table 141 ⟨1, [], [false,false,false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨2, [true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ := by rfl
theorem qp1 (n : Nat) (T : List Bool) : run0 table (26*n) ⟨2, [true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨2, [true,true,true,true,false] ++ rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true], [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
    sweepR table 2 [true,true,true,true,false] [] [false,false] [true,true] 26 rightPair n [true,true,true,true,true,true,true,true,true,true,true] ([true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)
theorem qp2 (n : Nat) (T : List Bool) : run0 table 75 ⟨2, [true,true,true,true,false] ++ rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true], [true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ = some ⟨1, rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true], [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ := by rfl
theorem qp3 (n : Nat) (T : List Bool) : run0 table (2*n) ⟨1, rep [true,true] n ++ [true,true,true,true,true,true,true,true,true,true,true], [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ = some ⟨1, [true,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
    sweepL table 1 [] [] [true,true] [false,false] 2 leftPair n [true,true,true,true,true,true,true,true,true,true,true] ([false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T)
theorem qp4 (n : Nat) (T : List Bool) : run0 table 11 ⟨1, [true,true,true,true,true,true,true,true,true,true,true], rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ = some ⟨1, [], [false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ := by rfl

/-- Exact first half, for an arbitrary untouched right suffix. -/
theorem pq (n : Nat) (T : List Bool) : run0 table (189+28*n) (P n T) = some (Q n T) := by
  have H := join0 (join0 (join0 (join0 (pq0 n T) (pq1 n T)) (pq2 n T)) (pq3 n T)) (pq4 n T)
  rw [show 128+26*n+51+2*n+10 = 189+28*n by omega] at H
  -- Isolate the three adjacent zeros before commuting them past the repeated gap.
  have h := congrArg (fun r : List Bool => r ++ ([true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)) (commute3 n)
  have e : (⟨1, [], [false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T⟩ : Z0) = Q n T := by
    have h' : rep [false,false] n ++ ([false,false,false] ++ ([true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)) =
        [false,false,false] ++ (rep [false,false] n ++ ([true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)) := by
      simpa only [List.append_assoc] using h
    simp only [List.append_assoc]
    change (⟨1, [], [false,false,false,false,false,false,false,false,false,false] ++ (rep [false,false] n ++ ([false,false,false] ++ ([true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true] ++ T)))⟩ : Z0) = Q n T
    rw [h']
    simp only [Q, List.append_assoc, List.cons_append, List.nil_append]
  exact H.trans (congrArg some e)

/-- Exact second half, appending one marker on the untouched suffix. -/
theorem qp (n : Nat) (T : List Bool) :
    run0 table (227+28*n) (Q n T) = some (P (n+1) ([false,true,true,true] ++ T)) := by
  have H := join0 (join0 (join0 (join0 (qp0 n T) (qp1 n T)) (qp2 n T)) (qp3 n T)) (qp4 n T)
  rw [show 141+26*n+75+2*n+11 = 227+28*n by omega] at H
  have h := congrArg (fun r : List Bool => r ++ ([true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T)) (commute3 n)
  have e : (⟨1, [], [false,false,false,false,false,false,false,false,false,false,false] ++ rep [false,false] n ++ [false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T⟩ : Z0) = P (n+1) ([false,true,true,true] ++ T) := by
    have h' : rep [false,false] n ++ ([false,false,false] ++ ([true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T)) =
        [false,false,false] ++ (rep [false,false] n ++ ([true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T)) := by
      simpa only [List.append_assoc] using h
    simp only [List.append_assoc]
    change (⟨1, [], [false,false,false,false,false,false,false,false,false,false,false] ++ (rep [false,false] n ++ ([false,false,false] ++ ([true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true] ++ T)))⟩ : Z0) = P (n+1) ([false,true,true,true] ++ T)
    rw [h']
    simp only [P, rep, List.append_assoc, List.cons_append, List.nil_append]
  exact H.trans (congrArg some e)

theorem growth (n : Nat) : run0 table (416+56*n) (family n) = some (family (n+1)) := by
  have H := join0 (pq n (rep [false,true,true,true] n)) (qp n (rep [false,true,true,true] n))
  rw [show 189+28*n+(227+28*n) = 416+56*n by omega] at H
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 428 (fun n => 416+56*n) first (by intro n; omega) growth m hm

#print axioms growth
#print axioms never

end BB6.Agent20Raw132LDLB4929

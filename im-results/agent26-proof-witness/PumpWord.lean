import SweepPumping
namespace BB6.Agent26PumpWord
open BB6Coverage.Agent31Pump

theorem repadd (P : List Bool) (m n : Nat) : rep P m ++ rep P n = rep P (m+n) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.append_assoc,ih,show m+1+n=m+n+1 by omega,rep]

theorem repmul (P : List Bool) (a n : Nat) : rep (rep P a) n = rep P (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,repadd,Nat.mul_succ,Nat.add_comm a (a*n)]

theorem expand (pre P suf : List Bool) (a b n : Nat) :
    pre ++ rep P (a*n+b) ++ suf = pre ++ rep (rep P a) n ++ (rep P b ++ suf) := by
  rw [repmul,← repadd]; simp only [List.append_assoc]

/-- A word conjugacy lifts to any number of repetitions. -/
theorem conjugate (X Y W : List Bool) (h : X++W = W++Y) (n : Nat) :
    rep X n ++ W = W ++ rep Y n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, List.append_assoc, ih, ← List.append_assoc, h, List.append_assoc, ← rep]

theorem extendPrefix (u X Y W v : List Bool) (h : X++W = W++Y) (n : Nat) :
    u ++ rep X n ++ (W++v) = (u++W) ++ rep Y n ++ v := by
  simp only [List.append_assoc]
  rw [← List.append_assoc (rep X n) W v, conjugate X Y W h n, List.append_assoc]
end BB6.Agent26PumpWord

import PairedGapExit
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

abbrev shortMark : List Bool := [true,false,false]

/-- A shorter absorbing prefix than mark: the fourth cell is unconstrained. -/
theorem right_gap_shortMark (v : Variant) (a : Nat) (T R : List Bool) :
    run v (2*a+15) (rc B (shortMark ++ T) (revCode a ++ R)) =
      some (rc B (mark ++ (xs (a+2) ++ T)) R) := by
  cases a with
  | zero => rfl
  | succ a =>
    have h1 : run v 9 (rc B (shortMark ++ T) (revCode (a+1) ++ R)) =
        some (rc C (xs 3 ++ T) (xs a ++ ([false,false,true,true] ++ R))) := by
      simp only [revCode, List.append_assoc]
      rfl
    have h2 := rightC_xs v a (xs 3 ++ T) ([false,false,true,true] ++ R)
    have heq : xs a ++ (xs 3 ++ T) = xs (a+3) ++ T := by
      rw [← List.append_assoc, xs_add]
    rw [heq] at h2
    have h3 : run v 8 (rc C (xs (a+3) ++ T) ([false,false,true,true] ++ R)) =
        some (rc B (mark ++ (xs (a+3) ++ T)) R) := by rfl
    have h := chain v (chain v h1 h2) h3
    rw [show 9+2*a+8=2*(a+1)+15 by omega] at h
    simpa only [show a+1+2=a+3 by omega] using h

/-- After reaching 100, a nonempty sequence of complete reversed gaps
    is absorbed without any inspection of T. -/
theorem right_gaps_shortMark (v : Variant) (gs : List Nat) (a : Nat) (T R : List Bool) :
    run v (2*a+15+rightCost gs)
      (rc B (shortMark ++ T) (revCode a ++ (revCodes gs ++ R))) =
      some (rc B (mark ++ (gaps gs ++ (xs (a+2) ++ T))) R) := by
  exact chain v (right_gap_shortMark v a T (revCodes gs ++ R))
    (right_gaps v gs (xs (a+2) ++ T) R)

/-- Short-marker finalization returns to the blank-right B section. -/
theorem finish_shortMark (v : Variant) (T : List Bool) :
    run v 11 (rc B (shortMark ++ T) finish) =
      some (rc B ([true,true] ++ (xs 3 ++ T)) []) := by rfl

/-- Arbitrary legal leftward token path. Each edge represents a literal
    counted rewrite on arbitrary opposite tapes; no E0 or F1 is queried. -/
inductive LeftPath : Q → Q → List Bool → List Bool → Nat → Type where
  | nil (q : Q) : LeftPath q q [] [] 0
  | bx {q L R n} (p : LeftPath B q L R n) :
      LeftPath B q ([false,true] ++ L) (R ++ [false,true]) (2+n)
  | by {q L R n} (p : LeftPath D q L R n) :
      LeftPath B q (y ++ L) (R ++ [false,false,true]) (3+n)
  | dx {q L R n} (p : LeftPath F q L R n) :
      LeftPath D q ([false,true] ++ L) (R ++ [true,true]) (2+n)
  | fx {q L R n} (p : LeftPath B q L R n) :
      LeftPath F q ([false,true] ++ L) (R ++ [false,false]) (2+n)
  | fy {q L R n} (p : LeftPath D q L R n) :
      LeftPath F q (y ++ L) (R ++ [false,false,false]) (3+n)

theorem LeftPath.sound {p q : Q} {L R : List Bool} {n : Nat}
    (path : LeftPath p q L R n) (v : Variant) (T U : List Bool) :
    run v n (lc p (L ++ T) U) = some (lc q T (R ++ U)) := by
  induction path generalizing T U with
  | nil => rfl
  | bx path ih =>
    simp only [List.append_assoc]
    exact chain v (by rfl : run v 2 (lc B ([false,true] ++ (_ ++ T)) U) =
      some (lc B (_ ++ T) ([false,true] ++ U))) (ih T ([false,true] ++ U))
  | by path ih =>
    simp only [List.append_assoc]
    exact chain v (by rfl : run v 3 (lc B (y ++ (_ ++ T)) U) =
      some (lc D (_ ++ T) ([false,false,true] ++ U))) (ih T ([false,false,true] ++ U))
  | dx path ih =>
    simp only [List.append_assoc]
    exact chain v (by rfl : run v 2 (lc D ([false,true] ++ (_ ++ T)) U) =
      some (lc F (_ ++ T) ([true,true] ++ U))) (ih T ([true,true] ++ U))
  | fx path ih =>
    simp only [List.append_assoc]
    exact chain v (by rfl : run v 2 (lc F ([false,true] ++ (_ ++ T)) U) =
      some (lc B (_ ++ T) ([false,false] ++ U))) (ih T ([false,false] ++ U))
  | fy path ih =>
    simp only [List.append_assoc]
    exact chain v (by rfl : run v 3 (lc F (y ++ (_ ++ T)) U) =
      some (lc D (_ ++ T) ([false,false,false] ++ U))) (ih T ([false,false,false] ++ U))

theorem left_start_one (v : Variant) (T : List Bool) :
    run v 2 (rc B (true::T) []) = some (lc B T [false,true]) := by rfl

theorem left_start_two (v : Variant) (T : List Bool) :
    run v 3 (rc B ([true,true]++T) []) = some (lc D T finish) := by rfl

/-- Exceptional 100 prefix, provided two alternating tokens follow. -/
theorem left_start_exceptional (v : Variant) (T : List Bool) :
    run v 21 (rc B ([true,false,false,true,false,true,false,true] ++ T) []) =
      some (lc B T [false,false,true,true,false,false,false,true,true,false,false,true]) := by rfl

#print axioms right_gap_shortMark
#print axioms right_gaps_shortMark
#print axioms finish_shortMark
#print axioms LeftPath.sound
#print axioms left_start_exceptional
end BB6.Agent43.PairedGapSweep

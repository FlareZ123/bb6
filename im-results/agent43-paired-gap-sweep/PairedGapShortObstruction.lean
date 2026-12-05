import PairedGapSweep
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

theorem short_positive_halts (v : Variant) (gs : List Nat) (T : List Bool) :
    run v (leftCost gs+6)
      (rc B ([true,true] ++ (gaps gs ++ (y ++ T))) []) = none := by
  have h0 : run v 3 (rc B ([true,true] ++ (gaps gs ++ (y ++ T))) []) =
      some (lc D (gaps gs ++ (y ++ T)) finish) := by rfl
  have h1 := left_gaps v gs (y ++ T) finish
  have h2 : run v 3 (lc D (y ++ T) (revCodes gs ++ finish)) = none := by rfl
  have h := chain v h0 h1
  have hh : run v (3+leftCost gs+3) (rc B ([true,true] ++ (gaps gs ++ (y ++ T))) []) = none := by
    change iter (step v) (3+leftCost gs+3) _ = none
    rw [iter_add]
    change (run v (3+leftCost gs) _).bind (run v 3)=none
    rw [h]
    exact h2
  rw [show 3+leftCost gs+3=leftCost gs+6 by omega] at hh
  exact hh

/-- At gap length exactly two, a negative separator does not have the
    reserve required by signed_repair. The repair creates a positive
    gap of length one. This is a true primitive-run obstruction,
    uniformly in every preceding positive gap and untouched suffix. -/
theorem short_negative_return (v : Variant) (gs : List Nat) (b : Nat) (T : List Bool) :
    run v (leftCost gs+rightCost gs+29)
      (rc B ([true,true] ++ (gaps gs ++
        (xs 2 ++ (false :: (xs (b+1) ++ T))))) []) =
    some (rc B ([true,true] ++ (gaps (1::gs) ++
      (y ++ (xs b ++ T)))) []) := by
  let W := false :: (xs (b+1) ++ T)
  let R := revCodes gs ++ finish
  let U := y ++ (xs b ++ T)
  have h0 : run v 3 (rc B ([true,true] ++ (gaps gs ++ (xs 2 ++ W))) []) =
      some (lc D (gaps gs ++ (xs 2 ++ W)) finish) := by rfl
  have h1 := left_gaps v gs (xs 2 ++ W) finish
  have h2 : run v 4 (lc D (xs 2 ++ W) R) =
      some (lc B W ([false,false,true,true] ++ R)) := by rfl
  have h3 : run v 3 (lc B W ([false,false,true,true] ++ R)) =
      some (rc C U ([false,false,true,true] ++ R)) := by rfl
  have h4 : run v 8 (rc C U ([false,false,true,true] ++ R)) =
      some (rc B (mark ++ U) R) := by rfl
  have h5 := right_gaps v gs U finish
  have h6 : run v 11 (rc B (mark ++ gaps gs ++ U) finish) =
      some (rc B ([true,true] ++ (gaps (1::gs) ++ U)) []) := by rfl
  have h := chain v (chain v (chain v (chain v (chain v (chain v h0 h1) h2) h3) h4) h5) h6
  rw [show 3+leftCost gs+4+3+8+rightCost gs+11=leftCost gs+rightCost gs+29 by omega] at h
  exact h

theorem short_negative_halts (v : Variant) (gs : List Nat) (b : Nat) (T : List Bool) :
    run v (2*leftCost gs+rightCost gs+42)
      (rc B ([true,true] ++ (gaps gs ++
        (xs 2 ++ (false :: (xs (b+1) ++ T))))) []) = none := by
  have h := short_negative_return v gs b T
  have hh := short_positive_halts v (1::gs) (xs b ++ T)
  have ht : run v ((leftCost gs+rightCost gs+29)+(leftCost (1::gs)+6))
      (rc B ([true,true] ++ (gaps gs ++
        (xs 2 ++ (false :: (xs (b+1) ++ T))))) []) = none := by
    change iter (step v) _ _ = none
    rw [iter_add]
    change (run v (leftCost gs+rightCost gs+29) _).bind _ = none
    rw [h]
    exact hh
  rw [show (leftCost gs+rightCost gs+29)+(leftCost (1::gs)+6)=2*leftCost gs+rightCost gs+42
      by simp [leftCost]; omega] at ht
  exact ht

#print axioms short_positive_halts
#print axioms short_negative_return
#print axioms short_negative_halts
end BB6.Agent43.PairedGapSweep

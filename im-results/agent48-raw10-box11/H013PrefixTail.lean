import H013PrefixSummary
import H013ShadowBinary

namespace H013Separator
open H013Dyadic

/-- Exact stable F binary threshold for any fitting natural suffix. -/
theorem needStair_f_aBits (s n : Nat) (hs : s<2^n) :
    needStair (.stable .f) (aExceptionBits s n)=
      ⟨n,0,0,(2:Int)^n-1-2*(s:Int)⟩ := by
  induction n generalizing s with
  | zero =>
    have H : s=0 := by simp at hs; omega
    subst s
    simp [aExceptionBits,needStair,Stair.identity]
  | succ n ih =>
    have hfit : s/2<2^n := by rw [Nat.pow_succ] at hs; omega
    simp only [aExceptionBits]
    by_cases h : s%2=0
    · simp only [if_pos h]
      rw [needStair]
      change (needStairOne (.stable .f) .first).comp
        (needStair (.stable .f) (aExceptionBits (s/2) n))=_
      rw [ih _ hfit]
      simp [needStairOne,pushStair,Stair.addOffset,Stair.comp,Int.pow_succ,Int.natCast_ediv]
      omega
    · simp only [if_neg h]
      rw [needStair]
      change (needStairOne (.stable .f) .second).comp
        (needStair (.stable .f) (aExceptionBits (s/2) n))=_
      rw [ih _ hfit]
      simp [needStairOne,pushStair,Stair.addOffset,Stair.comp,Int.pow_succ,Int.natCast_ediv]
      omega

/-- Necessary and sufficient exact signed interval, not just a
sufficient uniform deficit bound. -/
theorem shadowOK_f_bits_iff (s n : Nat) (hs : s<2^n) (y : Int) :
    shadowOK (.stable .f) (aExceptionBits s n) y ↔
      -(2:Int)^(n+1)-1-2*(s:Int)≤y ∧
        y<(2:Int)^(n+1)-1-2*(s:Int) := by
  unfold shadowOK
  dsimp only
  rw [shadowFinish_project,shadowFinish_value,needStair_f_aBits _ _ hs]
  simp only [ExactControl.project,controlFinish_f]
  simp only [ControlView.isStableSafe,ControlView.closeStair,true_and]
  rw [← Stair.maxInput_comp]
  let f : Stair := (⟨n,0,0,(2:Int)^n-1-2*(s:Int)⟩ : Stair).comp ⟨2,0,0,-3⟩
  have H := f.eval_le_iff 0 y
  have K := f.eval_le_iff 1 y
  change f.maxInput y=0 ↔ _
  have E : f=⟨n+2,0,0,-(2:Int)^(n+1)-1-2*(s:Int)⟩ := by
    simp [f,Stair.comp,Int.pow_succ]
    omega
  rw [E] at H K ⊢
  simp [Stair.eval,Int.pow_succ] at H K
  simp only [Int.pow_succ]
  omega

/-- All prefix activation information has now been eliminated
exactly from the two stable saturation tests. -/
theorem shadowOK_prefixSummary_iff (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (y : Int) (h : s+(prefixSummary q ts).carry<2^n) :
    shadowOK (.stable q) (ts++aExceptionBits s n) y ↔
      shadowOK (.stable (prefixSummary q ts).mode)
        (aExceptionBits (s+(prefixSummary q ts).carry) n)
        ((prefixSummary q ts).stair.maxInput y) := by
  simp only [shadowOK,prefixSummary_exact q ts s n y h]

/-- Every fitting mixed prefix that normalizes to F has an exact,
constant-size saturation test in terms of its carry and staircase. -/
theorem shadowOK_prefix_F_iff (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (y : Int) (h : s+(prefixSummary q ts).carry<2^n)
    (hm : (prefixSummary q ts).mode=.f) :
    shadowOK (.stable q) (ts++aExceptionBits s n) y ↔
      -(2:Int)^(n+1)-1-2*((s+(prefixSummary q ts).carry:Nat):Int)
        ≤(prefixSummary q ts).stair.maxInput y ∧
      (prefixSummary q ts).stair.maxInput y
        <(2:Int)^(n+1)-1-2*((s+(prefixSummary q ts).carry:Nat):Int) := by
  rw [shadowOK_prefixSummary_iff q ts s n y h,hm,shadowOK_f_bits_iff _ _ h]

/-- The complete original-machine stable-root successor theorem,
parameterized by a mixed prefix and its binary suffix. -/
theorem stableEpoch_prefix_summary {v : NetView} (hv : v.saturatedRanked)
    (ts : List ExtendedToken) (s n : Nat)
    (he : v.epochTokens=ts++aExceptionBits s n)
    (hf : s+(prefixSummary .c0 ts).carry<2^n)
    (hs : shadowOK (.stable (prefixSummary .c0 ts).mode)
      (aExceptionBits (s+(prefixSummary .c0 ts).carry) n)
      ((prefixSummary .c0 ts).stair.maxInput 0)) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ r.saturatedRanked := by
  have H : shadowOK (.stable .c0) v.epochTokens 0 := by
    rw [he,shadowOK_prefixSummary_iff .c0 ts s n 0 hf]
    exact hs
  obtain ⟨hmode,hzero⟩ := (shadowOK_epoch v).1 H
  exact stableEpoch_rank_saturated hv hmode hzero

#print axioms needStair_f_aBits
#print axioms shadowOK_f_bits_iff
#print axioms shadowOK_prefix_F_iff
#print axioms stableEpoch_prefix_summary
end H013Separator

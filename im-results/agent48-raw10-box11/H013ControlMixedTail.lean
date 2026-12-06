import H013ControlMeasure

namespace H013Separator

private theorem binary_safe_start (q : RecoveryMode) (s n : Nat)
    (hs : 2<s) (h : 4*(s-2)<2^n) :
    (controlFinish (.stable q) (aExceptionBits s n)).isStableSafe := by
  have hn : 3≤n := by
    by_cases hn : n<3
    · have he : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases he with rfl|rfl|rfl <;> simp at h <;> omega
    · omega
  have hp : 8≤2^n := Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) hn
  cases q with
  | f => simp [controlFinish_f,ControlView.isStableSafe]
  | e => exact controlFinish_e_aBits_safe s n hs h
  | c0 => exact controlFinish_c0_aBits_safe s n (by omega)
  | f2 =>
    cases n with
    | zero => omega
    | succ n => simp [controlFinish_f2_aBits,ControlView.isStableSafe]

/-- A sufficient terminal-control theorem for an arbitrary mixed prefix.
Each forced activation through the binary suffix adds at most B to
its value, and strictly shortens the remaining mixed prefix. Thus at
most prefix.length such additions are needed. No capacity or phase
assumption on the stable part enters this bound. -/
theorem controlFinish_prefix_binary_safe (q : RecoveryMode) (ts : List ExtendedToken)
    (s n B : Nat) (hs : 2<s) (hB : 2^(tokenWidth ts+1)≤B)
    (h : 4*(s+ts.length*B-2)<2^n) :
    (controlFinish (.stable q) (ts++aExceptionBits s n)).isStableSafe := by
  rw [controlFinish_append]
  cases he : controlFinish (.stable q) ts with
  | stable r =>
    exact binary_safe_start r s n hs (by omega)
  | dormant v odd =>
    obtain ⟨hl,hw,hpos,hsize⟩ := controlFinish_stable_dormant_bound q ts v odd he
    have hv : v.size≤B := Nat.le_trans hsize hB
    have hb : (v.tokens.length+1)*B≤ts.length*B :=
      Nat.mul_le_mul_right B (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hb
    have hcarry : v.size+s<2^n := by omega
    rw [controlFinish_dormant_add v odd s n hpos hcarry]
    apply controlFinish_prefix_binary_safe _ v.tokens.reverse (v.size+s) n B
    · omega
    · rw [tokenWidth_reverse]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : tokenWidth v.tokens+1≤tokenWidth ts+1)) hB
    · rw [List.length_reverse]
      omega
termination_by ts.length
decreasing_by simpa using hl

/-- User-facing form with no auxiliary bound parameter. -/
theorem controlFinish_mixed_binary_safe (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (hs : 2<s)
    (h : 4*(s+ts.length*2^(tokenWidth ts+1)-2)<2^n) :
    (controlFinish (.stable q) (ts++aExceptionBits s n)).isStableSafe :=
  controlFinish_prefix_binary_safe q ts s n _ hs (Nat.le_refl _) h

/-- Any successful exact recovery meeting this sufficient criterion
closes to a stable root rather than hitting terminal C0 or dormant. -/
theorem finishRecovery_mixed_binary_stable {q : RecoveryMode} {net : NetView}
    {ts : List ExtendedToken} {s n : Nat} {u : RecoveryView}
    (hs : 2<s)
    (h : 4*(s+ts.length*2^(tokenWidth ts+1)-2)<2^n)
    (hf : finishRecovery (.stable q net) (ts++aExceptionBits s n)=some u) :
    ∃ r, rootViewClose u=some (.stable .f r) := by
  have H := controlFinish_mixed_binary_safe q ts s n hs h
  have hc := finishRecovery_control hf
  change controlFinish (.stable q) (ts++aExceptionBits s n)=u.control at hc
  rw [hc] at H
  cases u with
  | stable q net => cases q <;> simp [RecoveryView.control,ControlView.isStableSafe,rootViewClose] at *
  | dormant v => simp [RecoveryView.control,ControlView.isStableSafe] at H

#print axioms controlFinish_prefix_binary_safe
#print axioms finishRecovery_mixed_binary_stable
end H013Separator

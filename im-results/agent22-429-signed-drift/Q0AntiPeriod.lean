import Q0RankGapOrder

namespace BB429Q0Macro

/-- An anti-period in the normalized rank gap forces a genuine zero run,
which is impossible beyond the logarithmic positive-height budget. -/
theorem common_block_terminal_antiperiod_bound {p y q z d N P t s a}
    (h : FiniteInterior p y d N) (h' : FiniteInterior q z d N)
    (hgap : p 0 < q 0) (hP : p N ≤ P ∧ q N ≤ P) (hpow : P < 16^t)
    (hd : (q 0-p 0) ∣ 16^s*(16^a+1)*(((z N:Int)-(y N:Int)).toNat)) :
    N < s+2*t+a := by
  apply Classical.byContradiction
  intro hlong
  let m := N-t-s-a
  let L := q 0-p 0
  let f := fun i => ((z i:Int)-(y i:Int)).toNat
  have hqP := finite_rank_mono h' 0 N (by omega) (by omega)
  have hc := RankGapOrder.shared_affine_cone (b:=16) (N:=N) (P:=P) (t:=t)
    (by decide) p y q z (fun i => digit (d i)) (fun i => cost (d i))
    (fun i => offset (d i)) h.pstep h'.pstep h.ystep h'.ystep
    (fun i _ => by cases d i <;> decide) hgap (by omega)
    (h.interior 0 (by omega)).2 (h'.interior 0 (by omega)).2 hpow
  change (∀ i, t≤i → i≤N → 3*f i≤L) ∧
    (∀ i, t≤i → i<N → 16*f (i+1)=f i+L*digit (d i)) at hc
  have hz := RankGapOrder.zero_of_antiperiod (b:=16) (L:=L) (t:=t) (N:=N)
    (s:=s) (a:=a) (by dsimp [L]; omega) f (fun i => digit (d i)) hc.1 hc.2 hd
  have hpt := finite_rank_mono h t N (by omega) (by omega)
  have hyt := (h.interior t (by omega)).2
  have hypos := (h.interior (t+m) (by dsimp [m]; omega)).1
  have hrun := RankGapOrder.positive_zero_run_bound (b:=16) (t:=t) (m:=m)
    (by decide) (fun i => y (t+i)) (by simp; omega) hypos (by
      intro i hi
      have hh := hz.2 (t+i) (by omega) (by dsimp [m] at hi; omega)
      have hs := h.ystep (t+i) (by dsimp [m] at hi; omega)
      have hzero : d (t+i) = Digit.zero := by cases he : d (t+i) <;> simp_all [digit]
      rw [hzero] at hs
      simpa [digit,offset,Nat.add_assoc] using hs)
  dsimp [m] at hrun
  omega

theorem common_block_gap_antiperiod_bound {p y q z d N P t s a}
    (h : FiniteInterior p y d N) (h' : FiniteInterior q z d N)
    (hgap : p 0 < q 0) (hP : p N ≤ P ∧ q N ≤ P) (hpow : P < 16^t)
    (hd : (q 0-p 0) ∣ 16^s*(16^a+1)) :
    N < s+2*t+a := by
  apply common_block_terminal_antiperiod_bound h h' hgap hP hpow
  exact Nat.dvd_trans hd (Nat.dvd_mul_right ..)

#print axioms common_block_terminal_antiperiod_bound
#print axioms common_block_gap_antiperiod_bound
end BB429Q0Macro

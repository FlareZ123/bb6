import H013Spine
namespace H013Separator

/-- Uniform E recovery on an open normalized high-phase band.
The odd-part length can be arbitrary, so arbitrarily long initial
even carry runs are included, without an extra reserve of high bits. -/
theorem shadowOK_e_high_band_oddpart (m k r : Nat) (y : Int)
    (ho : m%2=1) (hlo : 2^r<8*m) (hhi : 20*m<3*2^r)
    (hy : -(2:Int)^(k+r-4)≤y) (hy0 : y≤0) :
    shadowOK (.stable .e) (aExceptionBits (2+2^k*m) (k+r)) y := by
  have hr : 6≤r := by
    by_cases h : 6≤r
    · exact h
    · have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
      rcases H with h|h|h|h|h|h <;> subst r <;> simp at hlo hhi <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, r=j+6 := ⟨r-6,by omega⟩
  have hn : (8:Nat)≤2^(j+3) := by
    rw [Nat.pow_add]; have := Nat.two_pow_pos j; omega
  have hP : (2:Nat)^(j+6)=8*2^(j+3) := by
    rw [show j+6=j+3+3 by omega,Nat.pow_add]; simp; omega
  rw [hP] at hhi
  have hm : m+5<2^(j+6) := by rw [hP]; omega
  have hb : (m+3)/2+1<2^(j+3) := by omega
  have hq : -(2:Int)^(j+1)≤(y+1)/2^(k+1) := by
    rw [Int.le_ediv_iff_mul_le (Int.pow_pos (by decide : (0:Int)<2))]
    rw [show k+(j+6)-4=k+j+2 by omega] at hy
    rw [Int.neg_mul,← Int.pow_add]
    rw [show j+1+(k+1)=k+j+2 by omega]
    omega
  have hq0 : (y+1)/2^(k+1)≤0 := by
    rw [Int.ediv_le_iff_le_mul (Int.pow_pos (by decide : (0:Int)<2))]
    have hp : (2:Int)≤2^(k+1) := by
      rw [Int.pow_succ]; have hp : (0:Int)<2^k := Int.pow_pos (by decide); omega
    omega
  have hpow : (2:Int)^(j+3)=4*2^(j+1) := by
    rw [show j+3=j+1+2 by omega,Int.pow_add]; simp; omega
  have hpos : (0:Int)<2^(j+1) := Int.pow_pos (by decide)
  have hy' : -(2:Int)^(j+3)-1≤2*((y+1)/2^(k+1)-1) := by rw [hpow]; omega
  rw [show j+6=(j+5)+1 by omega]
  unfold shadowOK
  rw [shadowFinish_e_oddpart m k (j+5) y (by simpa using hm) ho]
  change shadowOK (.stable .c0) (aExceptionBits ((m+3)/2) (j+5)) _
  exact shadowOK_c0_bits ((m+3)/2) (j+2) _ hb hy' (by omega)

theorem exists_binary_oddpart (a : Nat) (ha : 0<a) :
    ∃ k m : Nat, m%2=1 ∧ a=2^k*m := by
  by_cases ho : a%2=1
  · exact ⟨0,a,ho,by simp⟩
  · obtain ⟨k,m,hm,he⟩ := exists_binary_oddpart (a/2) (by omega)
    refine ⟨k+1,m,hm,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm,← he]
    omega
termination_by a

/-- No valuation calculation is required in the high band. -/
theorem shadowOK_e_high_band (s n : Nat) (y : Int)
    (hlo : 2^n<8*(s-2)) (hhi : 20*(s-2)<3*2^n)
    (hy : -(2:Int)^(n-4)≤y) (hy0 : y≤0) :
    shadowOK (.stable .e) (aExceptionBits s n) y := by
  have hp := Nat.two_pow_pos n
  have hs : 2<s := by omega
  obtain ⟨k,m,ho,he⟩ := exists_binary_oddpart (s-2) (by omega)
  have hk : k≤n := by
    by_cases h : k≤n
    · exact h
    · have hpow : 2^n≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 1≤m := by omega
      have hh := Nat.mul_le_mul_left (2^k) hm
      rw [Nat.mul_one,← he] at hh
      omega
  let r := n-k
  have hn : n=k+r := by dsimp [r]; omega
  have hL : 2^r<8*m := by
    rw [hn,Nat.pow_add,he,← Nat.mul_left_comm] at hlo
    exact Nat.lt_of_mul_lt_mul_left hlo
  have hH : 20*m<3*2^r := by
    rw [hn,Nat.pow_add,he,← Nat.mul_left_comm,Nat.mul_left_comm 3] at hhi
    exact Nat.lt_of_mul_lt_mul_left hhi
  have he' : s=2+2^k*m := by omega
  rw [hn,he']
  exact shadowOK_e_high_band_oddpart m k r y ho hL hH (by rwa [← hn]) hy0

#print axioms shadowOK_e_high_band_oddpart
#print axioms shadowOK_e_high_band

/-- Mode-independent binary-tail safety. Two normalized phase bands
suffice, with one signed-shadow reserve. No trailing-bit conditions
or valuation bound are needed. -/
theorem shadowOK_binary_bands (q : RecoveryMode) (s n : Nat) (y : Int)
    (hn : 6≤n) (hs : 2<s)
    (hb : s-2<2^(n-4) ∨ (2^n<8*(s-2) ∧ 20*(s-2)<3*2^n))
    (hy : -(2:Int)^(n-4)≤y) (hy0 : y≤0) :
    shadowOK (.stable q) (aExceptionBits s n) y := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+6 := ⟨n-6,by omega⟩
  rw [show j+6-4=j+2 by omega] at hb hy
  have hp : (4:Nat)≤2^(j+2) := by
    rw [Nat.pow_add]; have := Nat.two_pow_pos j; omega
  have hP : (2:Nat)^(j+6)=16*2^(j+2) := by
    rw [show j+6=j+2+4 by omega,Nat.pow_add]; simp; omega
  have hs4 : s+1<2^(j+4) := by
    rw [show j+4=j+2+2 by omega,Nat.pow_add]
    simp
    rcases hb with h|⟨h,h'⟩
    · omega
    · rw [hP] at h'; omega
  have hq : (4:Int)≤2^(j+2) := by exact_mod_cast hp
  have hQ : (2:Int)^(j+4)=4*2^(j+2) := by
    rw [show j+4=j+2+2 by omega,Int.pow_add]; simp; omega
  have hF : (2:Int)^(j+6)=16*2^(j+2) := by
    rw [show j+6=j+2+4 by omega,Int.pow_add]; simp; omega
  cases q with
  | c0 =>
    rw [show j+6=(j+3)+3 by omega]
    exact shadowOK_c0_bits s (j+3) y hs4 (by rw [hQ]; omega) hy0
  | e =>
    rcases hb with h|⟨h,h'⟩
    · rw [show j+6=(j+1)+5 by omega]
      exact shadowOK_e_bits s (j+1) y hs h (by change -(2:Int)^(j+2)-2≤y; omega) hy0
    · exact shadowOK_e_high_band s (j+6) y h h' (by rwa [show j+6-4=j+2 by omega]) hy0
  | f =>
    apply shadowOK_f_bits
    · rw [Int.pow_succ,hF]; omega
    · exact hy0
  | f2 =>
    rw [show j+6=(j+5)+1 by omega]
    unfold shadowOK
    rw [shadowFinish_f2_bits]
    change shadowOK (.stable .f) (aExceptionBits (s/2) (j+5)) _
    apply shadowOK_f_bits
    · rw [hF]; split <;> omega
    · split <;> omega

#print axioms shadowOK_binary_bands


/-- The arithmetic bands give an actual successful compressed epoch.
The mixed prefix is entirely summarized by its carry and staircase;
no assumption on the intermediate guards is needed here. -/
theorem spineStep_binary_bands (c : SpineRoot) (hv : c.cut.valid)
    (ts : List ExtendedToken) (s n : Nat)
    (he : (c.cut.head::c.cut.rest)++aExceptionBits 0 c.exp=ts++aExceptionBits s n)
    (hn : 6≤n)
    (hs : 2<s+(prefixSummary .c0 ts).carry)
    (hb : let t := s+(prefixSummary .c0 ts).carry-2
          t<2^(n-4) ∨ (2^n<8*t ∧ 20*t<3*2^n))
    (hy : -(2:Int)^(n-4)≤(prefixSummary .c0 ts).stair.maxInput (-2*(c.cut.debt:Int)))
    (hy0 : (prefixSummary .c0 ts).stair.maxInput (-2*(c.cut.debt:Int))≤0) :
    ∃ c', spineStep c=some c' := by
  dsimp only at hb
  have hf : s+(prefixSummary .c0 ts).carry<2^n := by
    have H : (2:Nat)^(n-4)≥4 := by
      exact Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
    have hP : (2:Nat)^n=16*2^(n-4) := by
      rw [show n=n-4+4 by omega,Nat.pow_add]; simp; omega
    rcases hb with h|⟨h,h'⟩ <;> rw [hP] at * <;> omega
  have H := shadowOK_binary_bands (prefixSummary .c0 ts).mode
    (s+(prefixSummary .c0 ts).carry) n _ hn hs hb hy hy0
  have hOK := (shadowOK_prefixSummary_iff .c0 ts s n (-2*(c.cut.debt:Int)) hf).2 H
  rw [← he] at hOK
  have hE : ∃ a,c.eval=some a ∧ a.error=0 := by
    unfold SpineRoot.eval
    rw [outputClose_zero_iff]
    unfold shadowOK at hOK
    have Hs := outputFinish_shadow (.stable .c0) ((c.cut.head::c.cut.rest)++aExceptionBits 0 c.exp) ⟨[],0,-2*(c.cut.debt:Int)⟩
    rw [← Hs] at hOK
    exact hOK
  obtain ⟨a,ha,hzero⟩ := hE
  obtain ⟨us,t,hu,hfixed⟩ := c.eval_frozenBase hv ha
  have hrev : a.tokens.reverse=t::us.reverse := by simp [hu,List.reverse_append]
  unfold spineStep
  simp [ha,hzero,hrev]

#print axioms spineStep_binary_bands

end H013Separator

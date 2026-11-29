import EvenParentFatalResidue

namespace Agent7EvenParentFatal

/-- Exact arbitrary-length odd-level source equations; H counts powers of
two consumed and W counts the mixed 2/3 budget, without logarithms. -/
inductive OddBudgetChain (a v : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil (x : Nat) : OddBudgetChain a v x x 0 1
  | snoc {x0 x y H W k m t : Nat}
      (prev : OddBudgetChain a v x0 x H W)
      (hk : a≤k+4) (hv : 2*k+5≤v)
      (heq : 2^(m+t+2)*y =
        3^(t+1)*(x+(2^(m+1)-1)*(2^(k+4)+(2*k+5)))) :
      OddBudgetChain a v x0 y (H+(m+t+2)) (W*(2^(m+2)*3^t))

private theorem contraction (m U v q : Nat) (hU : 6*v≤U)
    (hq : q≤2^(m+1)) : 3*(U+q*v)≤2^(m+2)*U := by
  have hm : 1≤2^m := Nat.one_le_pow m 2 (by decide)
  have hp : 2^(m+1)=2*2^m := by rw [Nat.pow_succ]; omega
  have hp2 : 2^(m+2)=4*2^m := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hqv := Nat.mul_le_mul_right v hq
  rw [hp] at hqv
  have hscale : 3*((2*2^m)*v)=2^m*(6*v) := by
    rw [show (6:Nat)=3*2 by decide]
    ac_rfl
  have hqv3 := Nat.mul_le_mul_left 3 hqv
  rw [hscale] at hqv3
  have hb := Nat.mul_le_mul_left (2^m) hU
  have hUle := Nat.mul_le_mul_right U hm
  simp only [Nat.one_mul] at hUle
  rw [Nat.mul_add,hp2, Nat.mul_assoc]
  omega

/-- Propagate the exact positive numerator and bound it by one multiplicative
budget for every chain length. No lower bound on intermediate precision. -/
theorem odd_budget_chain_decompose {a v x0 x H W : Nat}
    (hc : OddBudgetChain a v x0 x H W)
    (C b U : Nat) (h0 : x0=2^a*C+b) (hb : 0<b)
    (hb3 : 3∣b) (hU : b≤U) (hvU : 6*v≤U) :
    ∃ C' B, 2^H*x=2^a*C'+B ∧ 0<B ∧ 3∣B ∧ B≤W*U ∧ 2^H≤W := by
  induction hc with
  | nil =>
    exact ⟨C,b,by simpa using h0,hb,hb3,by simpa using hU,by decide⟩
  | @snoc x y H W k m t prev hk hv heq ih =>
    obtain ⟨C0,B0,hdec,hBpos,hB3,hBbound,hW⟩ := ih
    let q := 2^(m+1)-1
    let C1 := 3^(t+1)*(C0+2^H*q*2^(k+4-a))
    let B1 := 3^(t+1)*(B0+2^H*q*(2*k+5))
    have hpow : 2^(k+4)=2^a*2^(k+4-a) := by
      rw [←Nat.pow_add,show a+(k+4-a)=k+4 by omega]
    have hterm : 2^(H+(m+t+2))*y =
        3^(t+1)*(2^H*x+2^H*q*2^(k+4)+2^H*q*(2*k+5)) := by
      rw [Nat.pow_add,Nat.mul_assoc,heq]
      change 2^H*(3^(t+1)*(x+q*(2^(k+4)+(2*k+5))))=_
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    have hnew : 2^(H+(m+t+2))*y=2^a*C1+B1 := by
      rw [hterm,hdec,hpow]
      dsimp [C1,B1]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    have hB1pos : 0<B1 := by
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hB13 : 3∣B1 := by
      refine ⟨3^t*(B0+2^H*q*(2*k+5)),?_⟩
      dsimp [B1]
      rw [Nat.pow_succ]
      ac_rfl
    have hq : q≤2^(m+1) := Nat.sub_le _ _
    have hcon := contraction m U v q hvU hq
    have hs : 2^H*q*(2*k+5)≤W*(q*v) := by
      calc
        2^H*q*(2*k+5) ≤ (W*q)*v := Nat.mul_le_mul (Nat.mul_le_mul_right q hW) hv
        _ = W*(q*v) := by ac_rfl
    have hsum : B0+2^H*q*(2*k+5)≤W*(U+q*v) := by
      rw [Nat.mul_add W U (q*v)]
      exact Nat.add_le_add hBbound hs
    have hB1bound : B1≤(W*(2^(m+2)*3^t))*U := by
      calc
        B1 ≤ 3^(t+1)*(W*(U+q*v)) := Nat.mul_le_mul_left _ hsum
        _ = (W*3^t)*(3*(U+q*v)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (W*3^t)*(2^(m+2)*U) := Nat.mul_le_mul_left _ hcon
        _ = (W*(2^(m+2)*3^t))*U := by ac_rfl
    have ht : 2^t≤3^t := Nat.pow_le_pow_left (by decide) t
    have hfactor : 2^(m+t+2)=2^(m+2)*2^t := by
      rw [←Nat.pow_add,show m+2+t=m+t+2 by omega]
    have hW1 : 2^(H+(m+t+2))≤W*(2^(m+2)*3^t) := by
      rw [Nat.pow_add,hfactor]
      exact Nat.mul_le_mul hW (Nat.mul_le_mul_left _ ht)
    exact ⟨C1,B1,hnew,hB1pos,hB13,hB1bound,hW1⟩

/-- A chain under a strict mixed precision budget retains a positive small
dyadic residue at its final output. The separation controls both fatal tails. -/
theorem odd_budget_chain_residue {a v x0 x H W : Nat}
    (hc : OddBudgetChain a v x0 x H W)
    (C b U : Nat) (h0 : x0=2^a*C+b) (hb : 0<b)
    (hb3 : 3∣b) (hU : b≤U) (hvU : 6*v≤U)
    (hgap : W*((U+v)*(v+1))<2^a) :
    ∃ a' C' b', a'≤a ∧ x=2^a'*C'+b' ∧ 0<b' ∧
      3∣b' ∧ (b'+v)*(v+1)<2^a' := by
  obtain ⟨C0,B,hdec,hBpos,hB3,hBbound,hW⟩ :=
    odd_budget_chain_decompose hc C b U h0 hb hb3 hU hvU
  have hUpos : 0<U := by omega
  have hprod : 1≤(U+v)*(v+1) := Nat.mul_pos (by omega) (by omega)
  have hWle := Nat.mul_le_mul_left W hprod
  simp only [Nat.mul_one] at hWle
  have hH : H≤a := by
    have hp : 2^H≤2^a := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 hp
  let a' := a-H
  have hpow : 2^a=2^H*2^a' := by
    rw [←Nat.pow_add,show H+a'=a by dsimp [a']; omega]
  have hd1 : 2^H∣2^a*C0 := by
    refine ⟨2^a'*C0,?_⟩
    rw [hpow,Nat.mul_assoc]
  have hd2 : 2^H∣2^a*C0+B := ⟨x,hdec.symm⟩
  obtain ⟨b',hB⟩ := (Nat.dvd_add_iff_right hd1).2 hd2
  have hxmul : 2^H*x=2^H*(2^a'*C0+b') := by
    rw [hdec,hpow,hB,Nat.mul_add,Nat.mul_assoc]
  have hx : x=2^a'*C0+b' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hxmul
  have hbpos : 0<b' := by
    by_cases hz : b'=0
    · simp [hz] at hB
      omega
    · omega
  have hb3' : 3∣b' := by
    have hmod := Nat.mod_eq_zero_of_dvd hB3
    rw [hB,Nat.mul_mod] at hmod
    have hn := pow2_not_divisible_three H
    have hlt := Nat.mod_lt (2^H) (by decide : 0<3)
    have hr := Nat.mod_lt b' (by decide : 0<3)
    have hh : 2^H%3=1 ∨ 2^H%3=2 := by omega
    rcases hh with hh | hh
    · rw [hh,Nat.one_mul,Nat.mod_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    · rw [hh] at hmod
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have hbV : 2^H*(b'+v)≤W*(U+v) := by
    rw [Nat.mul_add,Nat.mul_add,←hB]
    have hvle := Nat.mul_le_mul_right v hW
    omega
  have hscale := Nat.mul_le_mul_right (v+1) hbV
  rw [Nat.mul_assoc,Nat.mul_assoc] at hscale
  have hbig : 2^H*((b'+v)*(v+1))<2^H*2^a' := by
    rw [←hpow]
    omega
  have hsize : (b'+v)*(v+1)<2^a' := by
    by_cases h : 2^a'≤(b'+v)*(v+1)
    · have hbad := Nat.mul_le_mul_left (2^H) h
      omega
    · omega
  exact ⟨a',C0,b',by dsimp [a']; omega,hx,hbpos,hb3',hsize⟩

/-- Necessary budget for a direct fatal odd output, for arbitrarily many
odd level exits. -/
theorem odd_budget_no_direct {a L x0 x H W : Nat}
    (hc : OddBudgetChain a (2*L+5) x0 x H W)
    (C b U : Nat) (h0 : x0=2^a*C+b) (hb : 0<b)
    (hb3 : 3∣b) (hU : b≤U) (hvU : 6*(2*L+5)≤U)
    (haL : a≤L+3)
    (hf : x+2*L+3=2^(L+3)) :
    2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  by_cases hgap : W*((U+(2*L+5))*(2*L+6))<2^a
  · have hh : W*((U+(2*L+5))*((2*L+5)+1))<2^a := by
      simpa only [show (2*L+5)+1=2*L+6 by omega] using hgap
    obtain ⟨a',C',b',ha',hx,hbp,hb3',hs⟩ :=
      odd_budget_chain_residue hc C b U h0 hb hb3 hU hvU hh
    have hmul := Nat.mul_le_mul_left (b'+(2*L+5)) (show 1≤(2*L+5)+1 by omega)
    simp only [Nat.mul_one] at hmul
    have hs' : b'+2*L+3<2^a' := by omega
    exact False.elim (no_direct a' L b' C' x hbp hs' (by omega) hx hf)
  · omega

/-- Necessary budget for an arbitrary final-even fatal tail. -/
theorem odd_budget_no_even_tail {a L w x0 x H W : Nat}
    (hc : OddBudgetChain a (2*L+5) x0 x H W)
    (C b U : Nat) (h0 : x0=2^a*C+b) (hb : 0<b)
    (hb3 : 3∣b) (hU : b≤U) (hvU : 6*(2*L+5)≤U)
    (haL : a≤L+4) (hx3 : 3∣x)
    (hf : x+2^w*(2*L+5)=2^(L+4)+(2*L+5)) :
    2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  by_cases hgap : W*((U+(2*L+5))*(2*L+6))<2^a
  · have hh : W*((U+(2*L+5))*((2*L+5)+1))<2^a := by
      simpa only [show (2*L+5)+1=2*L+6 by omega] using hgap
    obtain ⟨a',C',b',ha',hx,hbp,hb3',hs⟩ :=
      odd_budget_chain_residue hc C b U h0 hb hb3 hU hvU hh
    have hs' : (b'+(2*L+5))*(2*L+6)<2^a' := by
      simpa only [show (2*L+5)+1=2*L+6 by omega] using hs
    exact False.elim (no_even_tail a' w b' C' x L hbp hb3' hx3 hs'
      (by omega) hx hf)
  · omega

#print axioms odd_budget_chain_decompose
#print axioms odd_budget_chain_residue
#print axioms odd_budget_no_direct
#print axioms odd_budget_no_even_tail
end Agent7EvenParentFatal

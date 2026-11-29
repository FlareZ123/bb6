import SignedDyadicFatal

namespace BB6.Agent10.SignedDyadic

/-- Exact affine odd exits on signed integer coordinates. H counts consumed
    dyadic precision; W counts the mixed 2/3 weight. -/
inductive OddChain (a v : Nat) : Int → Int → Nat → Nat → Prop where
  | nil (x : Int) : OddChain a v x x 0 1
  | snoc {x0 x y : Int} {H W k m t : Nat}
      (prev : OddChain a v x0 x H W)
      (hk : a ≤ k+4) (hv : 2*k+5 ≤ v)
      (heq : (2:Int)^(m+t+2)*y =
        (3:Int)^(t+1)*(x+((2:Int)^(m+1)-1)*((2:Int)^(k+4)+(2*(k:Int)+5)))) :
      OddChain a v x0 y (H+(m+t+2)) (W*(2^(m+2)*3^t))

private theorem contraction (m U v q : Nat) (hU : 6*v ≤ U)
    (hq : q ≤ 2^(m+1)) : 3*(U+q*v) ≤ 2^(m+2)*U := by
  have hm : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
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
  rw [Nat.mul_add,hp2,Nat.mul_assoc]
  omega

private theorem three_dvd_three_pow_succ (t : Nat) : (3:Int) ∣ 3^(t+1) := by
  rw [Int.pow_succ]
  exact Int.dvd_mul_left _ _

/-- Unlike a positive residue chain, this also starts at a negative residue
    obtained by a primary resonance restart, and permits exact cancellation. -/
theorem chain_decompose {a v H W : Nat} {x0 x : Int}
    (hc : OddChain a v x0 x H W)
    (C b : Int) (U : Nat) (h0 : x0=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hU : b.natAbs ≤ U) (hvU : 6*v ≤ U) :
    ∃ C' B : Int, (2:Int)^H*x=2^a*C'+B ∧ 3∣C' ∧ 3∣B ∧
      B.natAbs≤W*U ∧ 2^H≤W := by
  induction hc with
  | nil => exact ⟨C,b,by simpa using h0,hC3,hb3,by simpa using hU,by decide⟩
  | @snoc x y H W k m t prev hk hv heq ih =>
    obtain ⟨C0,B0,hdec,hC03,hB03,hBbound,hW⟩ := ih
    let q : Nat := 2^(m+1)-1
    let C1 : Int := 3^(t+1)*(C0+2^H*(q:Int)*2^(k+4-a))
    let B1 : Int := 3^(t+1)*(B0+2^H*(q:Int)*(2*(k:Int)+5))
    have hpq : (q:Int) = (2:Int)^(m+1)-1 := by
      dsimp [q]
      have hp : 1≤2^(m+1) := Nat.one_le_pow _ 2 (by decide)
      rw [Int.natCast_sub hp, Int.natCast_pow]
      rfl
    rw [← hpq] at heq
    have hpow : (2:Int)^(k+4)=2^a*2^(k+4-a) := by
      rw [←Int.pow_add,show a+(k+4-a)=k+4 by omega]
    have hterm : (2:Int)^(H+(m+t+2))*y =
        3^(t+1)*((2:Int)^H*x+2^H*(q:Int)*2^(k+4)+2^H*(q:Int)*(2*(k:Int)+5)) := by
      rw [Int.pow_add,Int.mul_assoc,heq]
      grind
    have hnew : (2:Int)^(H+(m+t+2))*y=2^a*C1+B1 := by
      rw [hterm,hdec,hpow]
      dsimp [C1,B1]
      grind
    have hC13 : 3∣C1 := Int.dvd_mul_of_dvd_left (three_dvd_three_pow_succ t)
    have hB13 : 3∣B1 := Int.dvd_mul_of_dvd_left (three_dvd_three_pow_succ t)
    have hq : q≤2^(m+1) := by dsimp [q]; omega
    have hcon := contraction m U v q hvU hq
    have hs : 2^H*q*(2*k+5)≤W*(q*v) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_right q hW) hv
      simpa only [Nat.mul_assoc] using h
    have hsum : B0.natAbs+2^H*q*(2*k+5)≤W*(U+q*v) := by
      rw [Nat.mul_add W U (q*v)]
      exact Nat.add_le_add hBbound hs
    have habs : B1.natAbs ≤ 3^(t+1)*(B0.natAbs+2^H*q*(2*k+5)) := by
      dsimp [B1]
      rw [Int.natAbs_mul,Int.natAbs_pow]
      change 3^(t+1)*_ ≤ _
      apply Nat.mul_le_mul_left
      have h := Int.natAbs_add_le B0 ((2:Int)^H*(q:Int)*(2*(k:Int)+5))
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at h
      have hkv : (2*(k:Int)+5).natAbs = 2*k+5 := by omega
      rw [hkv] at h
      simpa using h
    have hB1bound : B1.natAbs≤(W*(2^(m+2)*3^t))*U := by
      calc
        B1.natAbs ≤ 3^(t+1)*(B0.natAbs+2^H*q*(2*k+5)) := habs
        _ ≤ 3^(t+1)*(W*(U+q*v)) := Nat.mul_le_mul_left _ hsum
        _ = (W*3^t)*(3*(U+q*v)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (W*3^t)*(2^(m+2)*U) := Nat.mul_le_mul_left _ hcon
        _ = (W*(2^(m+2)*3^t))*U := by ac_rfl
    have ht : 2^t≤3^t := Nat.pow_le_pow_left (by decide) t
    have hfactor : 2^(m+t+2)=2^(m+2)*2^t := by
      rw [←Nat.pow_add,show m+2+t=m+t+2 by omega]
    have hW1 : 2^(H+(m+t+2))≤W*(2^(m+2)*3^t) := by
      rw [Nat.pow_add,hfactor]
      exact Nat.mul_le_mul hW (Nat.mul_le_mul_left _ ht)
    exact ⟨C1,B1,hnew,hC13,hB13,hB1bound,hW1⟩

private theorem two_pow_mod_three (n : Nat) : (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem three_not_dvd_two_pow (n : Nat) : ¬ (3:Int) ∣ 2^n := by
  intro h
  have h0 := Int.emod_eq_zero_of_dvd h
  rcases two_pow_mod_three n with h1 | h1 <;> omega

/-- A strict mixed precision budget yields an integral signed residue, even
    if intermediate residual numerators cancel or change sign. -/
theorem chain_residue {a v H W : Nat} {x0 x : Int}
    (hc : OddChain a v x0 x H W)
    (C b : Int) (U : Nat) (h0 : x0=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hU : b.natAbs≤U) (hvU : 6*v≤U)
    (hUpos : 0<U) (hgap : W*((U+v)*(v+1))<2^a) :
    ∃ a' : Nat, ∃ C' b' : Int, a'≤a ∧ x=2^a'*C'+b' ∧ 3∣C' ∧ 3∣b' ∧
      (b'.natAbs+v)*(v+1)<2^a' := by
  obtain ⟨C0,B,hdec,hC03,hB3,hBbound,hW⟩ :=
    chain_decompose hc C b U h0 hC3 hb3 hU hvU
  have hprod : 1≤(U+v)*(v+1) := Nat.mul_pos (by omega) (by omega)
  have hWle := Nat.mul_le_mul_left W hprod
  simp only [Nat.mul_one] at hWle
  have hH : H≤a := by
    have hp : 2^H≤2^a := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 hp
  let a' := a-H
  have hpow : (2:Int)^a=2^H*2^a' := by
    rw [←Int.pow_add,show H+a'=a by dsimp [a']; omega]
  have hd1 : (2:Int)^H∣2^a*C0 := by
    refine ⟨2^a'*C0,?_⟩
    rw [hpow,Int.mul_assoc]
  have hd2 : (2:Int)^H∣2^a*C0+B := ⟨x,hdec.symm⟩
  have hd3 := Int.dvd_sub hd2 hd1
  have hd4 : (2:Int)^H∣B := by
    have he : 2^a*C0+B-(2:Int)^a*C0=B := by omega
    rwa [he] at hd3
  obtain ⟨b',hB⟩ := hd4
  have hxmul : (2:Int)^H*x=2^H*(2^a'*C0+b') := by
    rw [hdec,hpow,hB,Int.mul_add,Int.mul_assoc]
  have hx := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0)) hxmul
  have hb3' : 3∣b' := by
    have hmod := Int.emod_eq_zero_of_dvd hB3
    rw [hB,Int.mul_emod] at hmod
    rcases two_pow_mod_three H with hh | hh <;> rw [hh] at hmod
    · exact Int.dvd_of_emod_eq_zero (by omega)
    · exact Int.dvd_of_emod_eq_zero (by omega)
  have hBabs : B.natAbs=2^H*b'.natAbs := by
    rw [hB,Int.natAbs_mul,Int.natAbs_pow]
    rfl
  have hbV : 2^H*(b'.natAbs+v)≤W*(U+v) := by
    rw [Nat.mul_add,Nat.mul_add,←hBabs]
    have hvle := Nat.mul_le_mul_right v hW
    omega
  have hscale := Nat.mul_le_mul_right (v+1) hbV
  rw [Nat.mul_assoc,Nat.mul_assoc] at hscale
  have hpowN : 2^a=2^H*2^a' := by
    rw [←Nat.pow_add,show H+a'=a by dsimp [a']; omega]
  have hbig : 2^H*((b'.natAbs+v)*(v+1))<2^H*2^a' := by
    rw [←hpowN]
    omega
  have hsize : (b'.natAbs+v)*(v+1)<2^a' := by
    by_cases h : 2^a'≤(b'.natAbs+v)*(v+1)
    · have hbad := Nat.mul_le_mul_left (2^H) h
      omega
    · omega
  exact ⟨a',C0,b',by dsimp [a']; omega,hx,hC03,hb3',hsize⟩

/-- Exact signed mixed budget forced by direct fatality. -/
theorem budget_no_direct {a L H W : Nat} {x0 x : Int}
    (hc : OddChain a (2*L+5) x0 x H W)
    (C b : Int) (U : Nat) (h0 : x0=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hU : b.natAbs≤U) (hvU : 6*(2*L+5)≤U)
    (haL : a≤L+3) (hf : x=(2:Int)^(L+3)-(2*(L:Int)+3)) :
    2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  by_cases hgap : W*((U+(2*L+5))*(2*L+6))<2^a
  · have hh : W*((U+(2*L+5))*((2*L+5)+1))<2^a := by
      simpa only [show (2*L+5)+1=2*L+6 by omega] using hgap
    obtain ⟨a',C',b',ha',hx,hC3',hb3',hs⟩ :=
      chain_residue hc C b U h0 hC3 hb3 hU hvU (by omega) hh
    have hmul := Nat.le_mul_of_pos_right (n := b'.natAbs+(2*L+5)) (m := (2*L+5)+1) (by omega)
    have hab : (b'+(2*(L:Int)+3)).natAbs ≤ b'.natAbs+2*L+3 := by
      have h := Int.natAbs_add_le b' (2*(L:Int)+3)
      have he : (2*(L:Int)+3).natAbs=2*L+3 := by omega
      rw [he] at h
      omega
    have hs' : (b'+(2*(L:Int)+3)).natAbs < ((2:Int)^a').natAbs := by
      rw [Int.natAbs_pow]
      change _ < 2^a'
      omega
    have hbad := no_direct ((2:Int)^a') C' b' (2*(L:Int)+3) ((2:Int)^(L+3)) hC3'
      (three_not_dvd_two_pow _) (two_pow_dvd_of_le (by omega)) hs'
    exact False.elim (hbad (hx.symm.trans hf))
  · omega

/-- Exact signed mixed budget forced by a final-even fatal tail. -/
theorem budget_no_even {a L w H W : Nat} {x0 x : Int}
    (hc : OddChain a (2*L+5) x0 x H W)
    (C b : Int) (U : Nat) (h0 : x0=(2:Int)^a*C+b)
    (hC3 : 3∣C) (hb3 : 3∣b) (hU : b.natAbs≤U) (hvU : 6*(2*L+5)≤U)
    (haL : a≤L+4)
    (hf : x+(2:Int)^w*(2*(L:Int)+5)=(2:Int)^(L+4)+(2*(L:Int)+5)) :
    2^a≤W*((U+(2*L+5))*(2*L+6)) := by
  by_cases hgap : W*((U+(2*L+5))*(2*L+6))<2^a
  · have hh : W*((U+(2*L+5))*((2*L+5)+1))<2^a := by
      simpa only [show (2*L+5)+1=2*L+6 by omega] using hgap
    obtain ⟨a',C',b',ha',hx,hC3',hb3',hs⟩ :=
      chain_residue hc C b U h0 hC3 hb3 hU hvU (by omega) hh
    have hvabs : (2*(L:Int)+5).natAbs=2*L+5 := by omega
    have hs' : (b'.natAbs+(2*(L:Int)+5).natAbs)*((2*(L:Int)+5).natAbs+1)<((2:Int)^a').natAbs := by
      rw [hvabs,Int.natAbs_pow]
      exact hs
    have hcomp : (2:Int)^a'∣2^w ∨ (2:Int)^w∣2^a' := by
      rcases Nat.le_total a' w with h | h
      · exact Or.inl (two_pow_dvd_of_le h)
      · exact Or.inr (two_pow_dvd_of_le h)
    have hbad := no_even ((2:Int)^a') C' b' (2*(L:Int)+5) ((2:Int)^(L+4)) ((2:Int)^w)
      hC3' hb3' (three_not_dvd_two_pow _) (two_pow_dvd_of_le (by omega)) hcomp
      (by have h := Int.pow_pos (n := (2:Int)) (m := w) (by decide); omega) hs'
    rw [hx] at hf
    exact False.elim (hbad hf)
  · omega

#print axioms chain_decompose
#print axioms chain_residue
#print axioms budget_no_direct
#print axioms budget_no_even
end BB6.Agent10.SignedDyadic

import Lean

/-! A matching pair of affine inverse paths has a difference recurrence.
A rank gap dividing `b^s * (b^a - 1)` forces periodic digits after the
weak-cone burn-in, except for the last `s` steps. -/
namespace RankGapOrder

theorem iter_mod (b L : Nat) (z d : Nat → Nat) {t N : Nat}
    (hs : ∀ i, t ≤ i → i < N → b * z (i+1) = z i + L * d i)
    (i n : Nat) (hti : t ≤ i) (hN : i+n ≤ N) :
    z i % L = (b^n * z (i+n)) % L := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hstep := hs i hti (by omega)
    have he : z i % L = (b * z (i+1)) % L := by
      rw [hstep, Nat.add_mod]
      simp
    have hrest := ih (i+1) (by omega) (by omega)
    calc
      z i % L = (b * z (i+1)) % L := he
      _ = (b % L * (z (i+1) % L)) % L := Nat.mul_mod ..
      _ = (b % L * ((b^n * z (i+1+n)) % L)) % L := by rw [hrest]
      _ = (b * (b^n * z (i+1+n))) % L := (Nat.mul_mod ..).symm
      _ = (b^(n+1) * z (i+(n+1))) % L := by
        rw [Nat.pow_succ, show i+1+n = i+(n+1) by omega]
        ac_rfl

theorem periodic_powers {b L s a : Nat} (hb : 0 < b)
    (hd : L ∣ b^s * (b^a-1)) : b^(s+a) % L = b^s % L := by
  obtain ⟨k, hk⟩ := hd
  have hp : 1 ≤ b^a := Nat.pow_pos hb
  have hsum : b^(s+a) = b^s + L*k := by
    rw [Nat.pow_add, ← hk]
    calc
      b^s * b^a = b^s * ((b^a-1)+1) := by rw [Nat.sub_add_cancel hp]
      _ = b^s + b^s*(b^a-1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hsum, Nat.add_mod]
  simp

/-- Finite, preperiod-aware backward order restriction. -/
theorem period_of_gap {b L t N s a : Nat} (hb : 0 < b) (hL : 0 < L)
    (z d : Nat → Nat)
    (hc : ∀ i, t ≤ i → i ≤ N → 3*z i ≤ L)
    (hs : ∀ i, t ≤ i → i < N → b*z (i+1) = z i + L*d i)
    (hd : L ∣ b^s*(b^a-1)) :
    (∀ i, t ≤ i → i+a+s ≤ N → z i = z (i+a)) ∧
    (∀ i, t ≤ i → i+a+s < N → d i = d (i+a)) := by
  have hp := periodic_powers hb hd
  have he : ∀ i, t ≤ i → i+a+s ≤ N → z i = z (i+a) := by
    intro i hit hiN
    have hm := iter_mod b L z d hs i (s+a) hit (by omega)
    have hm' := iter_mod b L z d hs (i+a) s (by omega) (by omega)
    rw [show i+(s+a) = i+a+s by omega, Nat.mul_mod, hp, ← Nat.mul_mod, ← hm'] at hm
    rwa [Nat.mod_eq_of_lt (show z i < L by have := hc i hit (by omega); omega),
      Nat.mod_eq_of_lt (show z (i+a) < L by have := hc (i+a) (by omega) (by omega); omega)] at hm
  refine ⟨he, ?_⟩
  intro i hit hiN
  have h1 := hs i hit (by omega)
  have h2 := hs (i+a) (by omega) (by omega)
  rw [he i hit (by omega), he (i+1) (by omega) (by omega),
    show i+1+a = i+a+1 by omega] at h1
  exact Nat.eq_of_mul_eq_mul_left hL (by omega)

/-- Even the terminal slope can contribute cancellation in the order test. -/
theorem period_of_terminal {b L t N s a : Nat} (hb : 0 < b) (hL : 0 < L)
    (z d : Nat → Nat)
    (hc : ∀ i, t ≤ i → i ≤ N → 3*z i ≤ L)
    (hs : ∀ i, t ≤ i → i < N → b*z (i+1) = z i + L*d i)
    (hd : L ∣ b^s*(b^a-1)*z N) :
    (∀ i, t ≤ i → i+a+s ≤ N → z i = z (i+a)) ∧
    (∀ i, t ≤ i → i+a+s < N → d i = d (i+a)) := by
  obtain ⟨k,hk⟩ := hd
  have hp : 1 ≤ b^a := Nat.pow_pos hb
  have he : ∀ i, t ≤ i → i+a+s ≤ N → z i = z (i+a) := by
    intro i hit hiN
    let j := N-(i+a+s)
    have hj : i+a+s+j=N := by dsimp [j]; omega
    have h1 := iter_mod b L z d hs i (a+s+j) hit (by omega)
    have h2 := iter_mod b L z d hs (i+a) (s+j) (by omega) (by omega)
    rw [show i+(a+s+j)=N by omega] at h1
    rw [show i+a+(s+j)=N by omega] at h2
    have hprod : b^(a+s+j)*z N = b^(s+j)*z N + L*(k*b^j) := by
      rw [Nat.pow_add b (a+s) j, Nat.pow_add b a s, Nat.pow_add b s j, ← Nat.mul_assoc L k (b^j), ← hk]
      calc
        b^a*b^s*b^j*z N = ((b^a-1)+1)*b^s*b^j*z N := by rw [Nat.sub_add_cancel hp]
        _ = b^s*b^j*z N + b^s*(b^a-1)*z N*b^j := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.add_comm]
          ac_rfl
    rw [hprod, Nat.add_mod] at h1
    simp only [Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at h1
    rw [← h2, Nat.mod_eq_of_lt (show z i < L by have := hc i hit (by omega); omega),
      Nat.mod_eq_of_lt (show z (i+a) < L by have := hc (i+a) (by omega) (by omega); omega)] at h1
    exact h1
  refine ⟨he, ?_⟩
  intro i hit hiN
  have h1 := hs i hit (by omega)
  have h2 := hs (i+a) (by omega) (by omega)
  rw [he i hit (by omega), he (i+1) (by omega) (by omega),
    show i+1+a = i+a+1 by omega] at h1
  exact Nat.eq_of_mul_eq_mul_left hL (by omega)

/-- Anti-periods are stronger: two weak-cone residues cannot be
additive inverses unless both vanish. Terminal cancellation is allowed. -/
theorem zero_of_antiperiod {b L t N s a : Nat} (hL : 0 < L)
    (z d : Nat → Nat)
    (hc : ∀ i, t≤i → i≤N → 3*z i≤L)
    (hs : ∀ i, t≤i → i<N → b*z (i+1)=z i+L*d i)
    (hd : L ∣ b^s*(b^a+1)*z N) :
    (∀ i, t≤i → i+a+s≤N → z i=0 ∧ z (i+a)=0) ∧
    (∀ i, t≤i → i+a+s<N → d i=0) := by
  obtain ⟨k,hk⟩ := hd
  have he : ∀ i, t≤i → i+a+s≤N → z i=0 ∧ z (i+a)=0 := by
    intro i hit hiN
    let j := N-(i+a+s)
    have hj : i+a+s+j=N := by dsimp [j]; omega
    have h1 := iter_mod b L z d hs i (a+s+j) hit (by omega)
    have h2 := iter_mod b L z d hs (i+a) (s+j) (by omega) (by omega)
    rw [show i+(a+s+j)=N by omega] at h1
    rw [show i+a+(s+j)=N by omega] at h2
    have hprod : b^(a+s+j)*z N+b^(s+j)*z N=L*(k*b^j) := by
      rw [Nat.pow_add b (a+s) j, Nat.pow_add b a s, Nat.pow_add b s j, ← Nat.mul_assoc L k (b^j), ← hk, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      congr 1 <;> ac_rfl
    have hsum : (z i+z (i+a))%L=0 := by
      rw [Nat.add_mod, h1, h2, ← Nat.add_mod, hprod]
      simp
    have hlt : z i+z (i+a)<L := by
      have h1 := hc i hit (by omega)
      have h2 := hc (i+a) (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt] at hsum
    omega
  refine ⟨he,?_⟩
  intro i hit hiN
  have hh := hs i hit (by omega)
  rw [(he i hit (by omega) (by omega)).1,(he (i+1) (by omega) (by omega)).1, Nat.mul_zero, Nat.zero_add] at hh
  exact Nat.eq_of_mul_eq_mul_left hL (by simpa using hh.symm)

/-- Any common factor of the rank gap supported on the radix is also a
factor of the slope until the last few positions. -/
theorem slope_divisible {b L g t N s : Nat} (z d : Nat → Nat)
    (hg : g ∣ L) (hpow : g ∣ b^s)
    (hs : ∀ i, t ≤ i → i < N → b*z (i+1) = z i + L*d i)
    (i : Nat) (hti : t ≤ i) (hiN : i+s ≤ N) : g ∣ z i := by
  have hzero : ∀ j, t ≤ j → j < N → b*z (j+1) = z j + g*((L/g)*d j) := by
    intro j hj hjN
    have hL := Nat.div_mul_cancel hg
    rw [← Nat.mul_assoc, Nat.mul_comm g (L/g), hL]
    exact hs j hj hjN
  have hm := iter_mod b g z (fun j => (L/g)*d j) hzero i s hti hiN
  have hdiv : g ∣ b^s*z (i+s) := Nat.dvd_trans hpow (Nat.dvd_mul_right ..)
  rw [Nat.mod_eq_zero_of_dvd hdiv] at hm
  exact Nat.dvd_iff_mod_eq_zero.mpr hm

/-- Radix-independent finite burn-in. -/
theorem nonneg_after {b P t N : Nat} (hb : 0 < b) (f : Nat → Int)
    (h0 : -(P:Int) < f 0) (hs : ∀ i, i < N → f i ≤ (b:Int)*f (i+1))
    (hpow : P < b^t) (i : Nat) (hi : t ≤ i) (hiN : i ≤ N) : 0 ≤ f i := by
  have hb' : 0 < (b:Int) := by exact_mod_cast hb
  have hg (j : Nat) (hj : j ≤ N) : f 0 ≤ (b:Int)^j*f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        f 0 ≤ (b:Int)^j*f j := ih (by omega)
        _ ≤ (b:Int)^j*((b:Int)*f (j+1)) := Int.mul_le_mul_of_nonneg_left (hs j (by omega)) (Int.pow_nonneg (by omega))
        _ = (b:Int)^(j+1)*f (j+1) := by rw [Int.pow_succ, Int.mul_assoc]
  have hp : (P:Int) < (b:Int)^i := by
    have hh := Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right hb hi)
    exact_mod_cast hh
  apply Classical.byContradiction
  intro hn
  have hneg : f i ≤ -1 := by omega
  have hh := Int.mul_le_mul_of_nonneg_left hneg (Int.pow_nonneg (n:=b) (m:=i) (by omega))
  rw [Int.mul_neg, Int.mul_one] at hh
  have hgi := hg i hiN
  omega

/-- Exact difference reduction for two same-digit affine paths. -/
theorem shared_affine_cone {b N P t : Nat} (hb : 0 < b)
    (p y q z digits costs offsets : Nat → Nat)
    (hp : ∀ i, i < N → p (i+1)=p i+costs i)
    (hq : ∀ i, i < N → q (i+1)=q i+costs i)
    (hy : ∀ i, i < N → b*y (i+1)=y i+digits i*p i+offsets i)
    (hz : ∀ i, i < N → b*z (i+1)=z i+digits i*q i+offsets i)
    (hd : ∀ i, i < N → 3*digits i+1≤b)
    (hgap : p 0<q 0) (hP : q 0≤P)
    (hyi : 3*y 0<p 0) (hzi : 3*z 0<q 0) (hpow : P<b^t) :
    let L := q 0-p 0
    let f := fun i => ((z i:Int)-(y i:Int)).toNat
    (∀ i, t ≤ i → i ≤ N → 3*f i≤L) ∧
    (∀ i, t ≤ i → i < N → b*f (i+1)=f i+L*digits i) := by
  let L := q 0-p 0
  let f := fun i => (z i:Int)-(y i:Int)
  let g := fun i => (L:Int)-3*f i
  have hrank (i : Nat) (hi : i≤N) : q i=p i+L := by
    induction i with
    | zero => dsimp [L]; omega
    | succ i ih =>
      have h1 := hp i (by omega)
      have h2 := hq i (by omega)
      rw [ih (by omega)] at h2
      omega
  have hf (i : Nat) (hi : i<N) : (b:Int)*f (i+1)=f i+(L:Int)*(digits i:Int) := by
    have h1 : (b:Int)*(y (i+1):Int)=(y i:Int)+(digits i:Int)*(p i:Int)+(offsets i:Int) := by exact_mod_cast hy i hi
    have h2 : (b:Int)*(z (i+1):Int)=(z i:Int)+(digits i:Int)*(q i:Int)+(offsets i:Int) := by exact_mod_cast hz i hi
    have hq' : (q i:Int)=(p i:Int)+(L:Int) := by exact_mod_cast hrank i (by omega)
    rw [hq',Int.mul_add,Int.mul_comm (digits i:Int) (L:Int)] at h2
    dsimp [f]
    rw [Int.mul_sub]
    omega
  have hf0 : -(P:Int)<f 0 := by dsimp [f]; omega
  have hg0 : -(P:Int)<g 0 := by dsimp [g,f,L]; omega
  have hfm (i : Nat) (hi : i<N) : f i≤(b:Int)*f (i+1) := by
    have he := hf i hi
    have h := Int.mul_nonneg (Int.natCast_nonneg L) (Int.natCast_nonneg (digits i))
    omega
  have hgm (i : Nat) (hi : i<N) : g i≤(b:Int)*g (i+1) := by
    have he := hf i hi
    have hdi := hd i hi
    have h : 0≤(b:Int)-1-3*(digits i:Int) := by omega
    have hnon := Int.mul_nonneg (Int.natCast_nonneg L) h
    change (L:Int)-3*f i ≤ (b:Int)*((L:Int)-3*f (i+1))
    have he' : (b:Int)*((L:Int)-3*f (i+1)) = (b:Int)*(L:Int)-3*((b:Int)*f (i+1)) := by
      rw [Int.mul_sub]
      congr 1
      ac_rfl
    rw [he',he,Int.mul_add]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one, ← Int.mul_assoc] at hnon
    rw [Int.mul_comm (L:Int) 3, Int.mul_assoc] at hnon
    rw [Int.mul_comm (b:Int) (L:Int)]
    omega
  have hfpos (i : Nat) (hi : t≤i) (hiN : i≤N) : 0≤f i := nonneg_after hb f hf0 hfm hpow i hi hiN
  have hgpos (i : Nat) (hi : t≤i) (hiN : i≤N) : 0≤g i := nonneg_after hb g hg0 hgm hpow i hi hiN
  change (∀ i, t≤i → i≤N → 3*(f i).toNat≤L) ∧ (∀ i, t≤i → i<N → b*(f (i+1)).toNat=(f i).toNat+L*digits i)
  constructor
  · intro i hi hiN
    have h := hgpos i hi hiN
    dsimp [g] at h
    rw [← Int.toNat_of_nonneg (hfpos i hi hiN)] at h
    omega
  · intro i hi hiN
    have h := hf i hiN
    rw [← Int.toNat_of_nonneg (hfpos i hi (by omega)), ← Int.toNat_of_nonneg (hfpos (i+1) (by omega) (by omega))] at h
    exact_mod_cast h

/-- A positive path cannot repeatedly divide by the radix for at least
`t` steps if its starting height is less than `b^t`. -/
theorem positive_zero_run_bound {b t m : Nat} (hb : 0<b)
    (y : Nat → Nat) (h0 : y 0<b^t) (hpos : 0<y m)
    (hs : ∀ i, i<m → b*y (i+1)=y i) : m<t := by
  have he : ∀ i, i≤m → y 0=b^i*y i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [ih (by omega),←hs i (by omega),Nat.pow_succ,Nat.mul_assoc]
  have hm : b^m≤y 0 := by
    rw [he m (by omega)]
    exact Nat.le_mul_of_pos_right _ hpos
  by_cases hn : m<t
  · exact hn
  · have hle := Nat.pow_le_pow_right hb (show t≤m by omega)
    omega

#print axioms period_of_gap
#print axioms period_of_terminal
#print axioms zero_of_antiperiod
#print axioms positive_zero_run_bound
#print axioms slope_divisible
#print axioms shared_affine_cone
end RankGapOrder

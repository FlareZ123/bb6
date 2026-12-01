import Lean

namespace BB6.Agent10.PreparedWordCount

def gate (k : Nat) : Nat := 8*2^k-(2*k+3)
def seam (k : Nat) : Nat := 16*2^k+2*k+5

private theorem offset_small (n : Nat) : 2*(n+4)+3≤2^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega,Nat.pow_succ]
    omega

private theorem offset_le (k : Nat) (hk : 4≤k) : 2*k+3≤2^k := by
  have h := offset_small (k-4)
  rwa [show k-4+4=k by omega] at h

theorem gate_lower_cert (k : Nat) (hk : 4≤k) : 7*2^k≤gate k := by
  have h := offset_le k hk
  unfold gate
  omega

theorem source_sum_band_cert (k x : Nat) (hk : 4≤k)
    (hl : gate k≤x) (hu : x<gate (k+1)) :
    24*2^k<x+seam k ∧ x+seam k<32*2^k := by
  have h := offset_le k hk
  have h' := offset_le (k+1) (by omega)
  unfold gate at hl hu
  unfold seam
  rw [Nat.pow_succ] at hu h'
  omega

/-- Two possible normalizing shifts differ by at most one, uniformly
    in the original source level and regardless of the valuation. -/
theorem dyadic_increment_width_cert (A P d e : Nat) (hP : 0<P)
    (hdl : 12*A<16*(P*2^d)) (hdu : 7*(P*2^d)<16*A)
    (hel : 12*A<16*(P*2^e)) (heu : 7*(P*2^e)<16*A) :
    d≤e+1 ∧ e≤d+1 := by
  have aux (i j : Nat) (hil : 12*A<16*(P*2^i))
      (hju : 7*(P*2^j)<16*A) : j≤i+1 := by
    by_cases hn : j≤i+1
    · exact hn
    · have hij : i+2≤j := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0<2) hij
      rw [Nat.pow_add] at hp
      change 2^i*4≤2^j at hp
      have hm := Nat.mul_le_mul_left P hp
      have hmul : P*(2^i*4)=4*(P*2^i) := by ac_rfl
      rw [hmul] at hm
      have hx : 0<P*2^i := Nat.mul_pos hP (Nat.pow_pos (by decide))
      omega
  exact ⟨aux e d hel hdu,aux d e hdl heu⟩

/-- Every exact forced reset in its source and target bands obeys the
    level-independent pair of normalized shift inequalities. -/
theorem normalized_shift_cert (a k j x y : Nat)
    (hk : 4≤k) (hkj : k≤j)
    (hl : gate k≤x) (hu : x<gate (k+1))
    (hyl : gate j≤y) (hyu : y<gate (j+1))
    (h : 2^(a+1)*y=3^a*(x+seam k)) :
    12*3^a<16*(2^a*2^(j-k)) ∧ 7*(2^a*2^(j-k))<16*3^a := by
  obtain ⟨hs1,hs2⟩ := source_sum_band_cert k x hk hl hu
  have hy1 := Nat.le_trans (gate_lower_cert j (by omega)) hyl
  have hy2 : y<16*2^j := by
    unfold gate at hyu
    rw [Nat.pow_succ] at hyu
    omega
  have hshift : 2^j=2^k*2^(j-k) := by
    rw [←Nat.pow_add,show k+(j-k)=j by omega]
  have hpos : 0<2^k := Nat.pow_pos (by decide)
  have hlo : 24*3^a*2^k<(32*(2^a*2^(j-k)))*2^k := by
    calc
      24*3^a*2^k = 3^a*(24*2^k) := by ac_rfl
      _ < 3^a*(x+seam k) := Nat.mul_lt_mul_of_pos_left hs1 (Nat.pow_pos (by decide))
      _ = 2^(a+1)*y := h.symm
      _ < 2^(a+1)*(16*2^j) := Nat.mul_lt_mul_of_pos_left hy2 (Nat.pow_pos (by decide))
      _ = (32*(2^a*2^(j-k)))*2^k := by rw [Nat.pow_succ,hshift]; grind
  have hhi : (14*(2^a*2^(j-k)))*2^k<32*3^a*2^k := by
    calc
      (14*(2^a*2^(j-k)))*2^k=2^(a+1)*(7*2^j) := by rw [Nat.pow_succ,hshift]; grind
      _ ≤ 2^(a+1)*y := Nat.mul_le_mul_left _ hy1
      _ = 3^a*(x+seam k) := h
      _ < 3^a*(32*2^k) := Nat.mul_lt_mul_of_pos_left hs2 (Nat.pow_pos (by decide))
      _ = 32*3^a*2^k := by ac_rfl
  have h1 := Nat.lt_of_mul_lt_mul_right hlo
  have h2 := Nat.lt_of_mul_lt_mul_right hhi
  omega

theorem two_source_increments_cert (a k j x y k' j' x' y' : Nat)
    (hk : 4≤k) (hkj : k≤j) (hl : gate k≤x) (hu : x<gate (k+1))
    (hyl : gate j≤y) (hyu : y<gate (j+1))
    (h : 2^(a+1)*y=3^a*(x+seam k))
    (hk' : 4≤k') (hkj' : k'≤j') (hl' : gate k'≤x') (hu' : x'<gate (k'+1))
    (hyl' : gate j'≤y') (hyu' : y'<gate (j'+1))
    (h' : 2^(a+1)*y'=3^a*(x'+seam k')) :
    j-k≤j'-k'+1 ∧ j'-k'≤j-k+1 := by
  obtain ⟨h1,h2⟩ := normalized_shift_cert a k j x y hk hkj hl hu hyl hyu h
  obtain ⟨h3,h4⟩ := normalized_shift_cert a k' j' x' y' hk' hkj' hl' hu' hyl' hyu' h'
  exact dyadic_increment_width_cert (3^a) (2^a) (j-k) (j'-k') (Nat.pow_pos (by decide))
    h1 h2 h3 h4

/-- Coordinate sum provides a strictly increasing rank for any chain of
    distinct coordinatewise-monotone level itineraries. -/
def mass : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0+mass n (fun i => f i.succ)

theorem mass_mono_cert (n : Nat) (f g : Fin n → Nat)
    (h : ∀ i, f i≤g i) : mass n f≤mass n g := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h0 := h 0
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    simp only [mass]
    omega

theorem mass_eq_of_mono_cert (n : Nat) (f g : Fin n → Nat)
    (h : ∀ i, f i≤g i) (he : mass n f=mass n g) : f=g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have h0 := h 0
    have ht := mass_mono_cert n (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    simp only [mass] at he
    have e0 : f 0=g 0 := by omega
    have et : mass n (fun i => f i.succ)=mass n (fun i => g i.succ) := by omega
    have ef := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ) et
    funext i
    refine Fin.cases e0 (fun j => ?_) i
    exact congrFun ef j

theorem mass_strict_cert (n : Nat) (f g : Fin n → Nat)
    (h : ∀ i, f i≤g i) (hne : f≠g) : mass n f<mass n g := by
  have hm := mass_mono_cert n f g h
  by_cases hn : mass n f<mass n g
  · exact hn
  · exact False.elim (hne (mass_eq_of_mono_cert n f g h (by omega)))

theorem chain_rank_cert (n M : Nat) (f : Nat → Fin n → Nat)
    (h : ∀ i, i<M → ∀ j, f i j≤f (i+1) j)
    (hne : ∀ i, i<M → f i≠f (i+1)) :
    mass n (f 0)+M≤mass n (f M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hi := ih (fun i hi => h i (by omega)) (fun i hi => hne i (by omega))
    have hs := mass_strict_cert n (f M) (f (M+1)) (h M (by omega)) (hne M (by omega))
    omega

theorem mass_add_cert (n : Nat) (f g : Fin n → Nat) :
    mass n (fun i => f i+g i)=mass n f+mass n g := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem itinerary_count_cert (n M : Nat) (f : Nat → Fin n → Nat)
    (w : Fin n → Nat)
    (h : ∀ i, i<M → ∀ j, f i j≤f (i+1) j)
    (hne : ∀ i, i<M → f i≠f (i+1))
    (hw : ∀ j, f M j≤f 0 j+w j) : M≤mass n w := by
  have h1 := chain_rank_cert n M f h hne
  have h2 := mass_mono_cert n (f M) (fun j => f 0 j+w j) hw
  rw [mass_add_cert] at h2
  omega

#print axioms gate_lower_cert
#print axioms source_sum_band_cert
#print axioms dyadic_increment_width_cert
#print axioms normalized_shift_cert
#print axioms two_source_increments_cert
#print axioms mass_mono_cert
#print axioms mass_eq_of_mono_cert
#print axioms mass_strict_cert
#print axioms chain_rank_cert
#print axioms mass_add_cert
#print axioms itinerary_count_cert

/-- The gate scale is super-doubling, while the seam scale is
    sub-doubling.  These exact identities remove the quadratic loss in
    counting forced level itineraries. -/
private theorem gate_sub_bound (k : Nat) : 2*k+3≤8*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem gate_succ_cert (k : Nat) : gate (k+1)=2*gate k+2*k+1 := by
  have hb := gate_sub_bound k
  unfold gate
  rw [Nat.pow_succ]
  omega

theorem gate_mono_cert (k j : Nat) (h : k≤j) : gate k≤gate j := by
  induction j with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hj : k≤j
    · have h1 := ih hj
      rw [gate_succ_cert]
      omega
    · have hk : k=j+1 := by omega
      subst k
      exact Nat.le_refl _

theorem seam_succ_cert (k : Nat) : seam (k+1)+2*k+3=2*seam k := by
  unfold seam
  rw [Nat.pow_succ]
  omega

theorem seam_mono_cert (k j : Nat) (h : k≤j) : seam k≤seam j := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) h
  unfold seam
  omega

/-- All coordinates may be scaled by the same denominator D, so the
    comparison applies to the actual forced rational maps as well. -/
theorem first_pair_ratio_cert (D k x y : Nat) (hD : 0<D)
    (hx : D*gate k≤x) (hy : y<D*gate (k+1)) :
    y+D*seam k<2*(x+D*seam k) := by
  have hs : gate (k+1)<2*gate k+seam k := by
    rw [gate_succ_cert]
    unfold seam
    have hp : 1≤2^k := Nat.one_le_pow _ _ (by decide)
    omega
  have hm := Nat.mul_lt_mul_of_pos_left hs hD
  rw [Nat.mul_add,Nat.mul_left_comm D 2] at hm
  omega

theorem ratio_level_width_cert (D k j x y : Nat) (hD : 0<D)
    (hx : x<D*gate (k+1)) (hy : D*gate j≤y) (hr : y<2*x) :
    j≤k+1 := by
  by_cases hj : j≤k+1
  · exact hj
  · have h1 := gate_mono_cert (k+1+1) j (by omega)
    rw [gate_succ_cert (k+1)] at h1
    have h2 : 2*gate (k+1)≤gate j := by omega
    have hm := Nat.mul_le_mul_left D h2
    rw [Nat.mul_left_comm D 2] at hm
    omega

theorem ratio_preserved_cert (D k j x y : Nat) (hkj : k≤j)
    (hjk : j≤k+1) (hr : y<2*x) :
    y+D*seam j<2*(x+D*seam k) := by
  have hs : seam j≤2*seam k := by
    have h1 := seam_mono_cert j (k+1) hjk
    have h2 := seam_succ_cert k
    omega
  have hm := Nat.mul_le_mul_left D hs
  rw [Nat.mul_left_comm D 2] at hm
  omega

theorem forced_pair_mono_cert (D k j x y : Nat) (hxy : x≤y) (hkj : k≤j) :
    x+D*seam k≤y+D*seam j := by
  have h := Nat.mul_le_mul_left D (seam_mono_cert k j hkj)
  omega

theorem scaled_multiplier_ratio_cert (P x y : Nat) (hP : 0<P) (h : y<2*x) :
    P*y<2*(P*x) := by
  have hm := Nat.mul_lt_mul_of_pos_left h hP
  rwa [Nat.mul_left_comm P 2] at hm

theorem mass_ones_cert (n : Nat) : mass n (fun _ => 1)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mass,ih]
    omega

/-- If the width of every one of n coordinates is at most one,
    a chain of distinct ordered itineraries has at most n+1 elements. -/
theorem linear_itinerary_count_cert (n M : Nat) (f : Nat → Fin n → Nat)
    (h : ∀ i, i<M → ∀ j, f i j≤f (i+1) j)
    (hne : ∀ i, i<M → f i≠f (i+1))
    (hw : ∀ j, f M j≤f 0 j+1) : M≤n := by
  have hi := itinerary_count_cert n M f (fun _ => 1) h hne hw
  rwa [mass_ones_cert] at hi

#print axioms gate_succ_cert
#print axioms gate_mono_cert
#print axioms seam_succ_cert
#print axioms seam_mono_cert
#print axioms first_pair_ratio_cert
#print axioms ratio_level_width_cert
#print axioms ratio_preserved_cert
#print axioms forced_pair_mono_cert
#print axioms scaled_multiplier_ratio_cert
#print axioms mass_ones_cert
#print axioms linear_itinerary_count_cert

end BB6.Agent10.PreparedWordCount

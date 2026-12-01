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

end BB6.Agent10.PreparedWordCount

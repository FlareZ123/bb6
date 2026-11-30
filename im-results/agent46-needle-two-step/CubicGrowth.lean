import Std
namespace BB6.Agent46NeedleCubic

/-- A repeated valuation in a small-growth block forces cubic displacement. -/
theorem repeated_valuation (b Δ h v x y g g' u u' : Nat)
    (hx : x = 2^v * u) (hy : y = 2^v * u')
    (hg : 2*g + 3 = 2*v + 3*u)
    (hg' : 2*g' + 3 = 2*v + 3*u')
    (hlt : x < y) (hd : y-x ≤ Δ)
    (hh : h ≤ v) (hb : b ≤ 2^h*Δ)
    (hdiv : 2^h ∣ g) (hdiv' : 2^h ∣ g') :
    2*b^2 ≤ Δ^3 := by
  have p : 0 < 2^v := Nat.pow_pos (by decide)
  have uu : u < u' := by
    rw [hx,hy] at hlt
    exact (Nat.mul_lt_mul_left p).mp hlt
  have gg : g < g' := by omega
  have eq1 : 2*(g'-g) = 3*(u'-u) := by omega
  have eq2 : y-x = 2^v*(u'-u) := by rw [hx,hy,Nat.mul_sub_left_distrib]
  have eq3 : 3*(y-x) = 2^(v+1)*(g'-g) := by
    rw [eq2, Nat.pow_succ, Nat.mul_assoc, eq1, ← Nat.mul_assoc, Nat.mul_comm 3 (2^v), Nat.mul_assoc]
  have dv : 2^(v+1+h) ∣ 3*(y-x) := by
    rw [eq3,Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_sub hdiv' hdiv)
  have co : (2^(v+1+h)).Coprime 3 := Nat.Coprime.pow_left _ (by decide)
  have dv' := co.dvd_of_dvd_mul_left dv
  have bound : 2^(v+1+h) ≤ Δ := Nat.le_trans (Nat.le_of_dvd (by omega) dv') hd
  have pp : 2^(h+1+h) ≤ 2^(v+1+h) := Nat.pow_le_pow_right (by decide) (by omega)
  have q : 2*(2^h*2^h) ≤ Δ := by
    have e : 2^(h+1+h) = 2*(2^h*2^h) := by
      rw [Nat.pow_add,Nat.pow_succ]
      ac_rfl
    rw [← e]
    exact Nat.le_trans pp bound
  have b2 := Nat.mul_le_mul hb hb
  have h1 := Nat.mul_le_mul_left 2 b2
  have h2 := Nat.mul_le_mul_right (Δ*Δ) q
  calc
    2*b^2 = 2*(b*b) := by rw [Nat.pow_succ,Nat.pow_one]
    _ ≤ 2*((2^h*Δ)*(2^h*Δ)) := h1
    _ = (2*(2^h*2^h))*(Δ*Δ) := by ac_rfl
    _ ≤ Δ*(Δ*Δ) := h2
    _ = Δ^3 := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]; ac_rfl

#print axioms repeated_valuation

/-- Elementary finite pigeonhole principle, in core Lean. -/
theorem pigeon (n : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := hf 0 (by omega); omega
  | succ n ih =>
    by_cases H : ∃ j, 0 < j ∧ j ≤ n+1 ∧ f 0 = f j
    · obtain ⟨j,hj,hj',he⟩ := H
      exact ⟨0,j,hj,hj',he⟩
    · let g (i : Nat) := if f (i+1) < f 0 then f (i+1) else f (i+1)-1
      have ne : ∀ i, i ≤ n → f (i+1) ≠ f 0 := by
        intro i hi he
        exact H ⟨i+1,by omega,by omega,he.symm⟩
      have hg : ∀ i, i ≤ n → g i < n := by
        intro i hi
        have ha := hf (i+1) (by omega)
        have hb := hf 0 (by omega)
        have hc := ne i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i,j,hij,hj,he⟩ := ih g hg
      have ha := ne i (by omega)
      have hb := ne j hj
      dsimp [g] at he
      have he' : f (i+1) = f (j+1) := by
        split at he <;> split at he <;> omega
      exact ⟨i+1,j+1,by omega,by omega,he'⟩

/-- A finite nonempty sequence has an attained minimum. -/
theorem attained_min (n : Nat) (f : Nat → Nat) :
    ∃ i, i ≤ n ∧ ∀ j, j ≤ n → f i ≤ f j := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro j hj
    have he : j=0 := by omega
    simp [he]
  | succ n ih =>
    obtain ⟨i,hi,hmin⟩ := ih
    by_cases h : f i ≤ f (n+1)
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases hj' : j ≤ n
      · exact hmin j hj'
      · have : j=n+1 := by omega
        simpa [this] using h
    · refine ⟨n+1,by omega,?_⟩
      intro j hj
      by_cases hj' : j ≤ n
      · exact Nat.le_trans (by omega) (hmin j hj')
      · have : j=n+1 := by omega
        simp [this]

/-- Strict increase on a finite successful orbit prefix. -/
theorem strict_prefix (N : Nat) (b : Nat → Nat)
    (hs : ∀ i, i < N → b i < b (i+1)) :
    ∀ i j, i < j → j ≤ N → b i < b j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    by_cases h : i=j
    · subst i; exact hs j (by omega)
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hs j (by omega))

/-- A block of n+2 successful Space Needle steps, with valuations below n,
forces displacement Delta with Delta^3 >= 2*b(0)^2. The hypotheses are
exact shifted-counter equations, with no approximations. -/
theorem block_growth (n : Nat) (b v u g : Nat → Nat)
    (hval : ∀ i, i < n+2 → v i < n)
    (hrep : ∀ i, i < n+2 → b i = 2^(v i)*u i)
    (hgap : ∀ i, i < n+2 → 2*g i+3 = 2*v i+3*u i)
    (hu : ∀ i, i < n+2 → 3 ≤ u i)
    (hstep : ∀ i, i < n+2 → b (i+1)=b i+g i) :
    2*(b 0)^2 ≤ (b (n+2)-b 0)^3 := by
  let Δ := b (n+2)-b 0
  have hpos : ∀ i, i < n+2 → 3 ≤ g i := by
    intro i hi
    have := hgap i hi
    have := hu i hi
    omega
  have hstrict : ∀ i, i < n+2 → b i < b (i+1) := by
    intro i hi
    have := hpos i hi
    have := hstep i hi
    omega
  have hs := strict_prefix (n+2) b hstrict
  have hmono : ∀ i j, i ≤ j → j ≤ n+2 → b i ≤ b j := by
    intro i j hij hj
    by_cases h : i=j
    · simp [h]
    · exact Nat.le_of_lt (hs i j (by omega) hj)
  have hgΔ : ∀ i, i < n+2 → g i ≤ Δ := by
    intro i hi
    have h1 := hmono 0 i (by omega) (by omega)
    have h2 := hmono (i+1) (n+2) (by omega) (by omega)
    have h3 := hstep i hi
    dsimp [Δ]; omega
  have hΔ : 3 ≤ Δ := Nat.le_trans (hpos 0 (by omega)) (hgΔ 0 (by omega))
  have huΔ : ∀ i, i < n+2 → u i ≤ Δ := by
    intro i hi
    have := hgΔ i hi
    have := hgap i hi
    omega
  obtain ⟨k,hk,hmin⟩ := attained_min (n+1) v
  have hb : b 0 ≤ 2^(v k)*Δ := by
    have h1 := hmono 0 k (by omega) (by omega)
    rw [hrep k (by omega)] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (huΔ k (by omega)))
  have hdvd : ∀ i, i < n+2 → 2^(v k) ∣ b i := by
    intro i hi
    rw [hrep i hi]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (hmin i (by omega))) (Nat.dvd_mul_right _ _)
  have hgdvd : ∀ i, i ≤ n → 2^(v k) ∣ g i := by
    intro i hi
    have h := Nat.dvd_sub (hdvd (i+1) (by omega)) (hdvd i (by omega))
    rw [hstep i (by omega), Nat.add_sub_cancel_left] at h
    exact h
  obtain ⟨i,j,hij,hj,he⟩ := pigeon n v (fun i hi => hval i (by omega))
  have hjrep := hrep j (by omega)
  have hjgap := hgap j (by omega)
  rw [← he] at hjrep hjgap
  have hd : b j-b i ≤ Δ := by
    have h1 := hmono 0 i (by omega) (by omega)
    have h2 := hmono j (n+2) (by omega) (by omega)
    dsimp [Δ]; omega
  exact repeated_valuation (b 0) Δ (v k) (v i) (b i) (b j) (g i) (g j) (u i) (u j)
    (hrep i (by omega)) hjrep (hgap i (by omega)) hjgap (hs i j hij (by omega)) hd
    (hmin i (by omega)) hb (hgdvd i (by omega)) (hgdvd j hj)

#print axioms pigeon
#print axioms attained_min
#print axioms block_growth

/-- Cubic block growth implies a quadratic absolute increment above a cube. -/
theorem cube_increment (k b d : Nat) (hk : k^3 ≤ b) (hd : 2*b^2 ≤ d^3) : k^2 ≤ d := by
  by_cases h : d < k^2
  · have h1 := Nat.pow_lt_pow_left (n:=3) h (by decide)
    have h2 := Nat.pow_le_pow_left hk 2
    have eq : (k^2)^3 = (k^3)^2 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    rw [eq] at h1
    omega
  · omega

theorem cube_next (k : Nat) (hk : 1 ≤ k) : (k+1)^3 ≤ k^3+7*k^2 := by
  have h1 : k ≤ k*k := by simpa using Nat.mul_le_mul_left k hk
  have h2 : 1 ≤ k*k := Nat.le_trans hk h1
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- For any finite successful prefix with every valuation below n,
 seven blocks of n+2 steps advance the guaranteed cube lower bound. -/
theorem cube_prefix (N n : Nat) (b v u g : Nat → Nat)
    (hval : ∀ i, i < N → v i < n)
    (hrep : ∀ i, i < N → b i = 2^(v i)*u i)
    (hgap : ∀ i, i < N → 2*g i+3 = 2*v i+3*u i)
    (hu : ∀ i, i < N → 3 ≤ u i)
    (hstep : ∀ i, i < N → b (i+1)=b i+g i)
    (hroot : 1 ≤ b 0) :
    ∀ k, 7*(n+2)*k ≤ N → (k+1)^3 ≤ b (7*(n+2)*k) := by
  let L := n+2
  have hstrict : ∀ i, i < N → b i < b (i+1) := by
    intro i hi
    have := hstep i hi
    have := hgap i hi
    have := hu i hi
    omega
  have hs := strict_prefix N b hstrict
  have hblock : ∀ t, t+L ≤ N → 2*(b t)^2 ≤ (b (t+L)-b t)^3 := by
    intro t ht
    have H := block_growth n (fun i => b (t+i)) (fun i => v (t+i))
      (fun i => u (t+i)) (fun i => g (t+i))
      (fun i hi => hval (t+i) (by omega))
      (fun i hi => hrep (t+i) (by omega))
      (fun i hi => hgap (t+i) (by omega))
      (fun i hi => hu (t+i) (by omega))
      (fun i hi => by rw [← Nat.add_assoc]; exact hstep (t+i) (by omega))
    simpa [L] using H
  have grow : ∀ t k j, t+L*j ≤ N → k^3 ≤ b t →
      k^3+j*k^2 ≤ b (t+L*j) := by
    intro t k j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj hb
      rw [Nat.mul_succ,← Nat.add_assoc] at hj ⊢
      have hprev := ih (by omega) hb
      have hd := cube_increment k (b (t+L*j)) (b (t+L*j+L)-b (t+L*j)) (by omega) (hblock _ hj)
      rw [Nat.succ_mul]
      have hmon := hs (t+L*j) (t+L*j+L) (by omega) hj
      omega
  intro k
  induction k with
  | zero => simpa using hroot
  | succ k ih =>
    intro hk
    have he : 7*L*(k+1) = 7*L*k+L*7 := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm L 7]
    change 7*L*(k+1) ≤ N at hk
    rw [he] at hk
    change (k+1+1)^3 ≤ b (7*L*(k+1))
    rw [he]
    have hprev : 7*(n+2)*k ≤ N := by
      change 7*L*k ≤ N
      omega
    have hp := ih hprev
    have hg := grow (7*L*k) (k+1) 7 hk hp
    exact Nat.le_trans (cube_next (k+1) (by omega)) hg

/-- Uniform fixed-target fuel: if B < 2^n and B < (k+1)^3, no successful
 prefix of length 7*(n+2)*k can stay at or below B. -/
theorem fixed_target_fuel (N n k B : Nat) (b v u g : Nat → Nat)
    (hB : B < 2^n) (hk : B < (k+1)^3)
    (hcap : ∀ i, i ≤ N → b i ≤ B)
    (hrep : ∀ i, i < N → b i = 2^(v i)*u i)
    (hgap : ∀ i, i < N → 2*g i+3 = 2*v i+3*u i)
    (hu : ∀ i, i < N → 3 ≤ u i)
    (hstep : ∀ i, i < N → b (i+1)=b i+g i)
    (hroot : 1 ≤ b 0) : N < 7*(n+2)*k := by
  have hval : ∀ i, i < N → v i < n := by
    intro i hi
    by_cases h : n ≤ v i
    · have hp := Nat.pow_le_pow_right (n:=2) (by decide) h
      have hq : 2^(v i) ≤ b i := by
        rw [hrep i hi]
        have hm := Nat.mul_le_mul_left (2^(v i)) (show 1 ≤ u i by have := hu i hi; omega)
        simpa using hm
      have := hcap i (by omega)
      omega
    · omega
  by_cases hN : 7*(n+2)*k ≤ N
  · have h := cube_prefix N n b v u g hval hrep hgap hu hstep hroot k hN
    have := hcap (7*(n+2)*k) hN
    omega
  · omega

#print axioms cube_increment
#print axioms cube_next
#print axioms cube_prefix
#print axioms fixed_target_fuel
end BB6.Agent46NeedleCubic

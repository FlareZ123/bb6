import ValuationWordGrowth
namespace BB6.Agent46NeedleCubic

/-- One high-order block increases b by at least k^(r+1) if b≥k^(r+2). -/
theorem power_increment (r k b d : Nat) (hk : k^(r+2)≤b)
    (hd : 2^r*b^(r+1)≤d^(r+2)) : k^(r+1)≤d := by
  by_cases h : d<k^(r+1)
  · have h1 := Nat.pow_lt_pow_left (n:=r+2) h (by omega)
    have h2 := Nat.pow_le_pow_left hk (r+1)
    have eq : (k^(r+1))^(r+2)=(k^(r+2))^(r+1) := by
      rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (r+1) (r+2)]
    rw [eq] at h1
    have h3 : b^(r+1)≤2^r*b^(r+1) := by
      simpa using Nat.mul_le_mul_right (b^(r+1)) (Nat.one_le_pow r 2 (by decide))
    omega
  · omega

/-- Uniform bound on the gap between consecutive p-th powers. -/
theorem power_next (p k : Nat) (hk : 1≤k) :
    (k+1)^(p+1) ≤ k^(p+1)+(2^(p+1)-1)*k^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    let C := 2^(p+1)-1
    have hC : 2^(p+2)-1=1+2*C := by
      rw [Nat.pow_succ (n:=2) (m:=p+1)]
      have hp := Nat.one_le_pow (p+1) 2 (by decide)
      dsimp [C]; omega
    have hpow : k^p≤k^(p+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := Nat.mul_le_mul_left C hpow
    calc
      (k+1)^(p+1+1) = (k+1)^(p+1)*(k+1) := Nat.pow_succ _ _
      _ ≤ (k^(p+1)+C*k^p)*(k+1) := Nat.mul_le_mul_right _ ih
      _ = k^(p+2)+k^(p+1)+C*k^(p+1)+C*k^p := by
        rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.mul_assoc C,← Nat.pow_succ,← Nat.pow_succ]
        simp only [Nat.succ_eq_add_one]
        rw [show p+1+1=p+2 by omega]
        ac_rfl
      _ ≤ k^(p+2)+k^(p+1)+C*k^(p+1)+C*k^(p+1) := by omega
      _ = k^(p+2)+(2^(p+2)-1)*k^(p+1) := by
        rw [hC,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega

/-- The higher-order block length. -/
def wordBlock (n r : Nat) : Nat := n^r+r+1

/-- The number of such blocks needed to move from k^(r+2) to (k+1)^(r+2). -/
def wordMultiplier (r : Nat) : Nat := 2^(r+2)-1

/-- Uniform growth on all finite successful prefixes; no future nonhalting assumption. -/
theorem word_prefix (N n r : Nat) (b v u g : Nat → Nat)
    (hn : 0<n) (hr : 0<r)
    (hval : ∀ i, i<N → v i<n)
    (hrep : ∀ i, i<N → b i=2^(v i)*u i)
    (hgap : ∀ i, i<N → 2*g i+3=2*v i+3*u i)
    (hu : ∀ i, i<N → 3≤u i)
    (hstep : ∀ i, i<N → b (i+1)=b i+g i)
    (hroot : 1≤b 0) :
    ∀ k, wordMultiplier r*wordBlock n r*k≤N →
      (k+1)^(r+2)≤b (wordMultiplier r*wordBlock n r*k) := by
  let L := wordBlock n r
  let C := wordMultiplier r
  have hL : 0<L := by dsimp [L,wordBlock]; omega
  have hstrict : ∀ i, i<N → b i<b (i+1) := by
    intro i hi
    have := hstep i hi
    have := hgap i hi
    have := hu i hi
    omega
  have hs := strict_prefix N b hstrict
  have hblock : ∀ t, t+L≤N → 2^r*(b t)^(r+1)≤(b (t+L)-b t)^(r+2) := by
    intro t ht
    have ht' : t+(n^r+r+1)≤N := ht
    have H := word_block_growth n r (fun i => b (t+i)) (fun i => v (t+i))
      (fun i => u (t+i)) (fun i => g (t+i)) hn hr
      (fun i hi => hval (t+i) (by omega))
      (fun i hi => hrep (t+i) (by omega))
      (fun i hi => hgap (t+i) (by omega))
      (fun i hi => hu (t+i) (by omega))
      (fun i hi => by rw [← Nat.add_assoc]; exact hstep (t+i) (by omega))
    simpa [L,wordBlock] using H
  have grow : ∀ t k j, t+L*j≤N → k^(r+2)≤b t →
      k^(r+2)+j*k^(r+1)≤b (t+L*j) := by
    intro t k j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj hb
      rw [Nat.mul_succ,← Nat.add_assoc] at hj ⊢
      have hprev := ih (by omega) hb
      have hd := power_increment r k (b (t+L*j)) (b (t+L*j+L)-b (t+L*j)) (by omega) (hblock _ hj)
      rw [Nat.succ_mul]
      have hmon := hs (t+L*j) (t+L*j+L) (by omega) hj
      omega
  intro k
  induction k with
  | zero => simpa using hroot
  | succ k ih =>
    intro hk
    change C*L*(k+1)≤N at hk
    have he : C*L*(k+1)=C*L*k+L*C := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm L C]
    rw [he] at hk
    change (k+1+1)^(r+2)≤b (C*L*(k+1))
    rw [he]
    have hprev : wordMultiplier r*wordBlock n r*k≤N := by
      change C*L*k≤N
      omega
    have hp := ih hprev
    have hg := grow (C*L*k) (k+1) C hk hp
    exact Nat.le_trans (power_next (r+1) (k+1) (by omega)) hg

/-- General finite-target fuel in terms of any strict power bounds for B. -/
theorem word_fixed_target (N n r k B : Nat) (b v u g : Nat → Nat)
    (hn : 0<n) (hr : 0<r) (hB : B<2^n) (hk : B<(k+1)^(r+2))
    (hcap : ∀ i, i≤N → b i≤B)
    (hrep : ∀ i, i<N → b i=2^(v i)*u i)
    (hgap : ∀ i, i<N → 2*g i+3=2*v i+3*u i)
    (hu : ∀ i, i<N → 3≤u i)
    (hstep : ∀ i, i<N → b (i+1)=b i+g i)
    (hroot : 1≤b 0) : N<wordMultiplier r*wordBlock n r*k := by
  have hval : ∀ i, i<N → v i<n := by
    intro i hi
    by_cases h : n≤v i
    · have hp := Nat.pow_le_pow_right (n:=2) (by decide) h
      have hq : 2^(v i)≤b i := by
        rw [hrep i hi]
        have hm := Nat.mul_le_mul_left (2^(v i)) (show 1≤u i by have := hu i hi; omega)
        simpa using hm
      have := hcap i (by omega)
      omega
    · omega
  by_cases hN : wordMultiplier r*wordBlock n r*k≤N
  · have h := word_prefix N n r b v u g hn hr hval hrep hgap hu hstep hroot k hN
    have := hcap (wordMultiplier r*wordBlock n r*k) hN
    omega
  · omega

/-- Explicit fuel without computing integer roots. -/
def wordFuel (B r : Nat) : Nat :=
  wordMultiplier r*wordBlock (Nat.log2 B+1) r*2^((Nat.log2 B+1)/(r+2)+1)

theorem wordFuel_bound (N r : Nat) (b v u g : Nat → Nat)
    (hr : 0<r)
    (hrep : ∀ i, i<N → b i=2^(v i)*u i)
    (hgap : ∀ i, i<N → 2*g i+3=2*v i+3*u i)
    (hu : ∀ i, i<N → 3≤u i)
    (hstep : ∀ i, i<N → b (i+1)=b i+g i)
    (hroot : 1≤b 0) : N<wordFuel (b N) r := by
  have hstrict : ∀ i, i<N → b i<b (i+1) := by
    intro i hi
    have := hstep i hi
    have := hgap i hi
    have := hu i hi
    omega
  have hs := strict_prefix N b hstrict
  have hcap : ∀ i, i≤N → b i≤b N := by
    intro i hi
    by_cases he : i=N
    · simp [he]
    · exact Nat.le_of_lt (hs i N (by omega) (by omega))
  have hne : b N≠0 := by have := hcap 0 (by omega); omega
  let n := Nat.log2 (b N)+1
  let k := 2^(n/(r+2)+1)
  have hB : b N<2^n := (Nat.log2_lt hne).mp (by dsimp [n]; omega)
  have hpow : n≤(n/(r+2)+1)*(r+2) := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<r+2)).mp (show n/(r+2)<n/(r+2)+1 by omega)
    omega
  have hk : b N<(k+1)^(r+2) := by
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) hpow
    rw [Nat.pow_mul] at hh
    exact Nat.lt_of_lt_of_le hB (Nat.le_trans hh (Nat.pow_le_pow_left (by omega : k≤k+1) (r+2)))
  exact word_fixed_target N n r k (b N) b v u g (by dsimp [n]; omega) hr hB hk hcap hrep hgap hu hstep hroot

#print axioms power_increment
#print axioms power_next
#print axioms word_prefix
#print axioms word_fixed_target
#print axioms wordFuel_bound
end BB6.Agent46NeedleCubic

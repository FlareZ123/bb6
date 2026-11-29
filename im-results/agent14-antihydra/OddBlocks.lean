import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent14Antihydra

def step (x : Nat) : Nat := x + x / 2

def iter (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => step (iter x n)

@[simp] theorem iter_zero (x : Nat) : iter x 0 = x := rfl
@[simp] theorem iter_succ (x n : Nat) : iter x (n + 1) = step (iter x n) := rfl

theorem step_odd_pow (q m : Nat) (hq : 0 < q) :
    step (1 + 2 ^ q * m) = 1 + 3 * 2 ^ (q - 1) * m := by
  have hq' : q = (q - 1) + 1 := by omega
  let w := 2 ^ (q - 1) * m
  have hpow : 2 ^ q * m = 2 * w := by
    rw [hq']
    simp [w, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
  have hdiv : (1 + 2 * w) / 2 = w := by omega
  unfold step
  rw [hpow, hdiv]
  rw [Nat.mul_assoc 3 (2 ^ (q - 1)) m]
  change 1 + 2 * w + w = 1 + 3 * w
  omega

theorem step_even_pow (q z : Nat) (hq : 0 < q) :
    step (2 ^ q * z) = 3 * 2 ^ (q - 1) * z := by
  have hq' : q = (q - 1) + 1 := by omega
  let w := 2 ^ (q - 1) * z
  have hpow : 2 ^ q * z = 2 * w := by
    rw [hq']
    simp [w, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
  have hdiv : (2 * w) / 2 = w := by omega
  unfold step
  rw [hpow, hdiv]
  rw [Nat.mul_assoc 3 (2 ^ (q - 1)) z]
  change 2 * w + w = 3 * w
  omega

theorem iter_add (x m n : Nat) : iter x (m + n) = iter (iter x m) n := by
  induction n with
  | zero => simp [iter]
  | succ n ih => simp [iter, ih]

theorem odd_prefix_aux (t : Nat) : ∀ r m : Nat,
    iter (1 + 2 ^ (t + r) * m) t = 1 + 3 ^ t * 2 ^ r * m := by
  induction t with
  | zero => intro r m; simp [iter]
  | succ t ih =>
      intro r m
      have hprev := ih (r + 1) m
      have hexp : t + 1 + r = t + (r + 1) := by omega
      rw [hexp]
      rw [iter, hprev]
      have hcur : 1 + 3 ^ t * 2 ^ (r + 1) * m = 1 + 2 * (3 ^ t * 2 ^ r * m) := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hcur]
      have hstep := step_odd_pow 1 (3 ^ t * 2 ^ r * m) (by omega)
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstep

theorem even_prefix_aux (t : Nat) : ∀ r z : Nat,
    iter (2 ^ (t + r) * z) t = 3 ^ t * 2 ^ r * z := by
  induction t with
  | zero => intro r z; simp [iter]
  | succ t ih =>
      intro r z
      have hprev := ih (r + 1) z
      have hexp : t + 1 + r = t + (r + 1) := by omega
      rw [hexp]
      rw [iter, hprev]
      have hcur : 3 ^ t * 2 ^ (r + 1) * z = 2 * (3 ^ t * 2 ^ r * z) := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hcur]
      have hstep := step_even_pow 1 (3 ^ t * 2 ^ r * z) (by omega)
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstep

theorem odd_even_block (V k m z : Nat)
    (hy : 1 + 3 ^ V * m = 2 ^ k * z) :
    iter (1 + 2 ^ V * m) (V + k) = 3 ^ k * z := by
  have hodd : iter (1 + 2 ^ V * m) V = 1 + 3 ^ V * m := by
    simpa using odd_prefix_aux V 0 m
  have heven : iter (2 ^ k * z) k = 3 ^ k * z := by
    simpa using even_prefix_aux k 0 z
  rw [iter_add, hodd, hy]
  exact heven

/-- Credit evolution from an arbitrary state and credit. -/
def creditFrom (x : Nat) (b : Int) : Nat → Int
  | 0 => b
  | n + 1 => if iter x n % 2 = 0 then creditFrom x b n + 2 else creditFrom x b n - 1

theorem creditFrom_add (x : Nat) (b : Int) (m n : Nat) :
    creditFrom x b (m + n) = creditFrom (iter x m) (creditFrom x b m) n := by
  induction n with
  | zero => simp [creditFrom]
  | succ n ih =>
      rw [Nat.add_succ]
      simp only [creditFrom]
      rw [iter_add, ih]

theorem pow_mul_even (q m : Nat) (hq : 0 < q) :
    2 ^ q * m = 2 * (2 ^ (q - 1) * m) := by
  have hq' : q = (q - 1) + 1 := by omega
  rw [hq', Nat.pow_succ]
  simp [Nat.mul_left_comm, Nat.mul_comm]

theorem pow_mul_mod_two (q m : Nat) (hq : 0 < q) :
    (2 ^ q * m) % 2 = 0 := by
  rw [pow_mul_even q m hq]
  simp

theorem one_add_pow_mod_two (q m : Nat) (hq : 0 < q) :
    (1 + 2 ^ q * m) % 2 = 1 := by
  rw [pow_mul_even q m hq]
  omega

theorem credit_odd_prefix_aux (t : Nat) : ∀ r m : Nat, ∀ b : Int,
    creditFrom (1 + 2 ^ (t + r) * m) b t = b - Int.ofNat t := by
  induction t with
  | zero => intro r m b; simp [creditFrom]
  | succ t ih =>
      intro r m b
      have hprev := ih r (3 * m) (b - 1)
      have hexp : t + 1 + r = t + r + 1 := by omega
      have hstart : (1 + 2 ^ (t + 1 + r) * m) % 2 = 1 := by
        rw [hexp]
        exact one_add_pow_mod_two (t + r + 1) m (by omega)
      have hstep : iter (1 + 2 ^ (t + 1 + r) * m) 1 =
          1 + 2 ^ (t + r) * (3 * m) := by
        rw [iter_succ]
        rw [hexp]
        have hs := step_odd_pow (t + r + 1) m (by omega)
        have hsub : (t + r + 1) - 1 = t + r := by omega
        rw [hsub] at hs
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
      have hcredit : creditFrom (1 + 2 ^ (t + 1 + r) * m) b 1 = b - 1 := by
        simp [creditFrom, hstart]
      have hcomp := creditFrom_add (1 + 2 ^ (t + 1 + r) * m) b 1 t
      rw [hstep, hcredit] at hcomp
      rw [Nat.add_comm 1 t] at hcomp
      rw [hcomp]
      have hprev' : creditFrom (1 + 2 ^ (t + r) * (3 * m)) (b - 1) t =
          (b - 1) - Int.ofNat t := hprev
      rw [hprev']
      simp [Int.natCast_succ]
      omega

theorem credit_even_prefix_aux (t : Nat) : ∀ r z : Nat, ∀ b : Int,
    creditFrom (2 ^ (t + r) * z) b t = b + Int.ofNat (2 * t) := by
  induction t with
  | zero => intro r z b; simp [creditFrom]
  | succ t ih =>
      intro r z b
      have hprev := ih r (3 * z) (b + 2)
      have hexp : t + 1 + r = t + r + 1 := by omega
      have hstart : (2 ^ (t + 1 + r) * z) % 2 = 0 := by
        rw [hexp]
        exact pow_mul_mod_two (t + r + 1) z (by omega)
      have hstep : iter (2 ^ (t + 1 + r) * z) 1 =
          2 ^ (t + r) * (3 * z) := by
        rw [iter_succ]
        rw [hexp]
        have hs := step_even_pow (t + r + 1) z (by omega)
        have hsub : (t + r + 1) - 1 = t + r := by omega
        rw [hsub] at hs
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
      have hcredit : creditFrom (2 ^ (t + 1 + r) * z) b 1 = b + 2 := by
        simp [creditFrom, hstart]
      have hcomp := creditFrom_add (2 ^ (t + 1 + r) * z) b 1 t
      rw [hstep, hcredit] at hcomp
      rw [Nat.add_comm 1 t] at hcomp
      rw [hcomp]
      have hprev' : creditFrom (2 ^ (t + r) * (3 * z)) (b + 2) t =
          (b + 2) + Int.ofNat (2 * t) := hprev
      rw [hprev']
      simp [Int.natCast_succ, Nat.mul_succ]
      omega

theorem odd_even_block_credit (V k m z : Nat)
    (hy : 1 + 3 ^ V * m = 2 ^ k * z) (b : Int) :
    creditFrom (1 + 2 ^ V * m) b (V + k) = b - Int.ofNat V + Int.ofNat (2 * k) := by
  have hodd : iter (1 + 2 ^ V * m) V = 1 + 3 ^ V * m := by
    simpa using odd_prefix_aux V 0 m
  have hfirst : creditFrom (1 + 2 ^ V * m) b V = b - Int.ofNat V := by
    simpa using credit_odd_prefix_aux V 0 m b
  have hsecond : creditFrom (2 ^ k * z) (b - Int.ofNat V) k =
      (b - Int.ofNat V) + Int.ofNat (2 * k) := by
    simpa using credit_even_prefix_aux k 0 z (b - Int.ofNat V)
  have hcomp := creditFrom_add (1 + 2 ^ V * m) b V k
  rw [hodd, hy, hfirst] at hcomp
  rw [hcomp]
  exact hsecond

theorem credit_odd_prefix (V m : Nat) (b : Int) (t : Nat) (ht : t ≤ V) :
    creditFrom (1 + 2 ^ V * m) b t = b - Int.ofNat t := by
  have hsum : t + (V - t) = V := by omega
  have h := credit_odd_prefix_aux t (V - t) m b
  rw [hsum] at h
  exact h

theorem credit_even_prefix (k z : Nat) (b : Int) (s : Nat) (hs : s ≤ k) :
    creditFrom (2 ^ k * z) b s = b + Int.ofNat (2 * s) := by
  have hsum : s + (k - s) = k := by omega
  have h := credit_even_prefix_aux s (k - s) z b
  rw [hsum] at h
  exact h

theorem odd_even_block_nonnegative (V k m z b : Nat)
    (hy : 1 + 3 ^ V * m = 2 ^ k * z) (hb : V ≤ b) :
    ∀ t, t ≤ V + k → 0 ≤ creditFrom (1 + 2 ^ V * m) (Int.ofNat b) t := by
  intro t ht
  by_cases htv : t ≤ V
  · have hform := credit_odd_prefix V m (Int.ofNat b) t htv
    rw [hform]
    have hbt : Int.ofNat t ≤ Int.ofNat b := Int.ofNat_le.mpr (by omega)
    omega
  · have htV : V ≤ t := by omega
    let s := t - V
    have hs : s ≤ k := by dsimp [s]; omega
    have htime : V + s = t := by dsimp [s]; omega
    have hodd0 : iter (1 + 2 ^ V * m) V = 1 + 3 ^ V * m := by
      simpa using odd_prefix_aux V 0 m
    have hodd : iter (1 + 2 ^ V * m) V = 2 ^ k * z := by
      rw [hodd0, hy]
    have hfirst : creditFrom (1 + 2 ^ V * m) (Int.ofNat b) V =
        Int.ofNat b - Int.ofNat V := credit_odd_prefix V m (Int.ofNat b) V (by omega)
    have hsecond : creditFrom (2 ^ k * z) (Int.ofNat b - Int.ofNat V) s =
        (Int.ofNat b - Int.ofNat V) + Int.ofNat (2 * s) :=
      credit_even_prefix k z (Int.ofNat b - Int.ofNat V) s hs
    have hcomp := creditFrom_add (1 + 2 ^ V * m) (Int.ofNat b) V s
    rw [← htime, hcomp, hodd, hfirst, hsecond]
    have hBV : Int.ofNat V ≤ Int.ofNat b := Int.ofNat_le.mpr hb
    have hpos : 0 ≤ Int.ofNat (2 * s) := Int.natCast_nonneg _
    omega

theorem odd_even_block_safe_iff (V k m z b : Nat)
    (hy : 1 + 3 ^ V * m = 2 ^ k * z) :
    (∀ t, t ≤ V + k → creditFrom (1 + 2 ^ V * m) (Int.ofNat b) t ≠ -1) ↔ V ≤ b := by
  constructor
  · intro hs
    by_cases hge : V ≤ b
    · exact hge
    · have hlt : b < V := by omega
      have ht : b + 1 ≤ V := by omega
      have htime : b + 1 ≤ V + k := by omega
      have hform := credit_odd_prefix V m (Int.ofNat b) (b + 1) ht
      have hcast : Int.ofNat (b + 1) = Int.ofNat b + 1 := Int.natCast_succ b
      have hhalt : creditFrom (1 + 2 ^ V * m) (Int.ofNat b) (b + 1) = -1 := by
        rw [hform, hcast]
        omega
      exact False.elim ((hs (b + 1) htime) hhalt)
  · intro hb t ht
    have hnonneg := odd_even_block_nonnegative V k m z b hy hb t ht
    omega

theorem pow_three_mod_two (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.pow_succ, Nat.mul_mod, ih]

theorem odd_even_block_parity (V k m z : Nat)
    (hm : m % 2 = 1) (hz : z % 2 = 1)
    (hy : 1 + 3 ^ V * m = 2 ^ k * z) :
    (1 + 3 ^ V * m) % 2 = 0 ∧
    (∀ t, t < V → iter (1 + 2 ^ V * m) t % 2 = 1) ∧
    (∀ s, s < k → iter (1 + 3 ^ V * m) s % 2 = 0) ∧
    iter (1 + 2 ^ V * m) (V + k) % 2 = 1 := by
  have h3V : 3 ^ V % 2 = 1 := pow_three_mod_two V
  have hoddm : (3 ^ V * m) % 2 = 1 := by
    rw [Nat.mul_mod, h3V, hm]
  have hyEven : (1 + 3 ^ V * m) % 2 = 0 := by omega
  refine ⟨hyEven, ?_, ?_, ?_⟩
  · intro t ht
    have hsum : t + (V - t) = V := by omega
    have h := odd_prefix_aux t (V - t) m
    rw [hsum] at h
    have hform : iter (1 + 2 ^ V * m) t = 1 + 2 ^ (V - t) * (3 ^ t * m) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    have hpow : (2 ^ (V - t) * (3 ^ t * m)) % 2 = 0 :=
      pow_mul_mod_two (V - t) (3 ^ t * m) (by omega)
    rw [hform]
    omega
  · intro s hs
    have hsum : s + (k - s) = k := by omega
    have h := even_prefix_aux s (k - s) z
    rw [hsum] at h
    have hform : iter (2 ^ k * z) s = 2 ^ (k - s) * (3 ^ s * z) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    have hpow : (2 ^ (k - s) * (3 ^ s * z)) % 2 = 0 :=
      pow_mul_mod_two (k - s) (3 ^ s * z) (by omega)
    have hinput : iter (1 + 3 ^ V * m) s = iter (2 ^ k * z) s := by rw [hy]
    rw [hinput, hform]
    exact hpow
  · have hfinal := odd_even_block V k m z hy
    rw [hfinal]
    have h3 : 3 ^ k % 2 = 1 := pow_three_mod_two k
    rw [Nat.mul_mod, h3, hz]

theorem seed_prefix : iter 8 3 = 27 ∧ creditFrom 8 0 3 = 6 := by
  decide

theorem seed_first_odd_block :
    iter 8 7 = 135 ∧ creditFrom 8 0 7 = 11 ∧
    (∀ t, t ≤ 4 → creditFrom 27 6 t ≠ -1) := by
  have hp := seed_prefix
  have hstate : iter 8 7 = iter (iter 8 3) 4 := by
    exact iter_add 8 3 4
  have hcredit : creditFrom 8 0 7 = creditFrom (iter 8 3) (creditFrom 8 0 3) 4 := by
    exact creditFrom_add 8 0 3 4
  have hy : 1 + 3 ^ 1 * 13 = 2 ^ 3 * 5 := by decide
  have hstateBlock := odd_even_block 1 3 13 5 hy
  have hcreditBlock := odd_even_block_credit 1 3 13 5 hy (6 : Int)
  have hsafe := (odd_even_block_safe_iff 1 3 13 5 6 hy).mpr (by decide)
  constructor
  · calc
      iter 8 7 = iter (iter 8 3) 4 := hstate
      _ = iter 27 4 := by rw [hp.1]
      _ = 3 ^ 3 * 5 := hstateBlock
      _ = 135 := by decide
  · constructor
    · calc
        creditFrom 8 0 7 = creditFrom (iter 8 3) (creditFrom 8 0 3) 4 := hcredit
        _ = creditFrom 27 6 4 := by rw [hp.1, hp.2]
        _ = 6 - 1 + 6 := hcreditBlock
        _ = 11 := by decide
    · simpa using hsafe

#print axioms odd_even_block
#print axioms odd_even_block_credit
#print axioms odd_even_block_safe_iff
#print axioms odd_even_block_parity
#print axioms seed_first_odd_block
end BB6.Agent14Antihydra

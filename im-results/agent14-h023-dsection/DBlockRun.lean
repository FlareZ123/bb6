import Std

namespace H023.Frontier

/-- On one fixed reset level and one historical even-unary block, the
prospective gate depth satisfies 2 d' + A = 3 d, with A constant.
The positive gap from A is multiplied by 3/2. -/
theorem gap_step (A d d' : Nat) (h : 2*d'+A=3*d)
    (hd : d≤A) (hd' : d'≤A) :
    2*(A-d')=3*(A-d) := by omega

theorem gap_iterate (x : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 2*x (i+1)=3*x i) :
    2^n*x n=3^n*x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    calc
      2^(n+1)*x (n+1) = 2^n*(2*x (n+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ = 2^n*(3*x n) := by rw [h n (by omega)]
      _ = 3*(2^n*x n) := by ac_rfl
      _ = 3*(3^n*x 0) := by rw [hn]
      _ = 3^(n+1)*x 0 := by rw [Nat.pow_succ]; ac_rfl

/-- If the last depth is still an eligible gate, the final gap is
divisible by four. Coprimality yields a sharp initial divisibility
obstruction for a sequence of same-block D contacts. -/
theorem gap_dvd (x : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 2*x (i+1)=3*x i) (h4 : x n % 4=0) :
    2^(n+2) ∣ x 0 := by
  have hd : 2^(n+2) ∣ 2^n*x n := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h4)
  rw [gap_iterate x n h] at hd
  exact ((show Nat.Coprime 2 3 by decide).pow (n+2) n).dvd_of_dvd_mul_left hd

/-- Bound on consecutive same-level same-block D transitions whose
endpoint is still eligible. This is a local affine-run bound, not a
bound on the number of reset levels or on the whole machine. -/
theorem D_block_run_bound (A n : Nat) (d : Nat → Nat)
    (h : ∀ i<n, 2*d (i+1)+A=3*d i)
    (hb : ∀ i≤n, d i≤A) (hA : A%4=3)
    (hd : d n %4=3) (hpos : d 0<A) :
    n+2 ≤ (A-d 0).log2 := by
  let x := fun i => A-d i
  have hg : ∀ i<n, 2*x (i+1)=3*x i :=
    fun i hi => gap_step A (d i) (d (i+1)) (h i hi)
      (hb i (by omega)) (hb (i+1) (by omega))
  have h4 : x n % 4=0 := by
    dsimp [x]
    have hn := hb n (by omega)
    omega
  have hp : 0 < x 0 := by dsimp [x]; omega
  have hm := Nat.le_of_dvd hp (gap_dvd x n hg h4)
  exact (Nat.le_log2 (by omega)).2 hm

#print axioms D_block_run_bound
end H023.Frontier

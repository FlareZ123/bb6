import Init
namespace H215

def defectCoordinate (a b : Int) : Int := 5*(a-3*b)-21

/-- Two consecutive remainder-two sections impose these arithmetic relations.
The transverse coordinate contracts by -1/4 while the longitudinal weight rises. -/
theorem repeated_residue_two (a b a' b' : Int)
    (ha : 4*a'+1 = 3*(a+b+2))
    (hb : 6*b'+5 = 2*a-3) :
    4*defectCoordinate a' b' = -defectCoordinate a b ∧
    4*a'+3*b' = 4*a+3*b+1 := by
  unfold defectCoordinate
  omega

theorem coordinate_nonzero (a b : Int) : defectCoordinate a b ≠ 0 := by
  unfold defectCoordinate
  omega

theorem coordinate_abs_step (a b a' b' : Int)
    (ha : 4*a'+1 = 3*(a+b+2))
    (hb : 6*b'+5 = 2*a-3) :
    4*(defectCoordinate a' b').natAbs = (defectCoordinate a b).natAbs := by
  have h := (repeated_residue_two a b a' b' ha hb).1
  have hh := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_neg] at hh
  exact hh

theorem repeated_residue_two_count (a b : Nat → Int) (t : Nat)
    (h : ∀ i < t, 4*a (i+1)+1 = 3*(a i+b i+2) ∧
      6*b (i+1)+5 = 2*a i-3) :
    4^t * (defectCoordinate (a t) (b t)).natAbs =
      (defectCoordinate (a 0) (b 0)).natAbs := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    have hs := coordinate_abs_step (a t) (b t) (a (t+1)) (b (t+1)) ht.1 ht.2
    rw [Nat.pow_succ, Nat.mul_assoc, hs]
    exact hp

theorem repeated_residue_two_bound (a b : Nat → Int) (t : Nat)
    (h : ∀ i < t, 4*a (i+1)+1 = 3*(a i+b i+2) ∧
      6*b (i+1)+5 = 2*a i-3) :
    4^t ≤ (defectCoordinate (a 0) (b 0)).natAbs := by
  have hc := repeated_residue_two_count a b t h
  have hp : 0 < (defectCoordinate (a t) (b t)).natAbs := by
    have hz := coordinate_nonzero (a t) (b t)
    omega
  rw [← hc]
  exact Nat.le_mul_of_pos_right _ hp

/-- No orbit can stay forever in this single affine branch. -/
theorem no_infinite_repeated_residue_two (a b : Nat → Int)
    (h : ∀ i, 4*a (i+1)+1 = 3*(a i+b i+2) ∧
      6*b (i+1)+5 = 2*a i-3) : False := by
  let z := (defectCoordinate (a 0) (b 0)).natAbs
  have hb := repeated_residue_two_bound a b (z+1) (fun i _ => h i)
  have hpow : z+1 ≤ 4^(z+1) := by
    have ha : ∀ n : Nat, n+1 ≤ 4^n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.pow_succ]
        omega
    have hh := ha (z+1)
    omega
  change 4^(z+1) ≤ z at hb
  omega

#print axioms repeated_residue_two_bound
#print axioms no_infinite_repeated_residue_two
end H215

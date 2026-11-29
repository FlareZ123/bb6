import Branch29ParametricSignedTree

/-!
# 2-adic slope invariant for branch-29 affine families

The parametric family maps act on the slope pair (uA,dA).  This file
formalizes the invariant v₂(dA)=v₂(uA)+1 and its exact change under F.
The EF/SF extension follows in the next section.
-/

namespace BB429Branch29Parametric

/-- The 2-adic valuation on natural numbers, using Lean's exact integer
trailing-zero implementation. -/
def v2 (n : Nat) : Nat := Int.trailingZeros (n : Int)

/-- The odd part of a nonzero natural, viewed as an integer. -/
def oddQuotient (n : Nat) : Int := (n : Int) >>> v2 n

theorem oddQuotient_odd (n : Nat) (hn : n ≠ 0) :
    oddQuotient n % 2 = 1 := by
  unfold oddQuotient v2
  exact Int.shiftRight_trailingZeros_mod_two (by exact_mod_cast hn)

/-- Reconstruct a positive natural from its odd part and 2-adic valuation. -/
theorem reconstruct (n : Nat) (hn : n ≠ 0) :
    (n : Int) = oddQuotient n <<< v2 n := by
  unfold oddQuotient v2
  symm
  exact Int.shiftRight_shiftLeft_cancel
    (Int.two_pow_trailingZeros_dvd (by exact_mod_cast hn))

theorem v2_two_mul (n : Nat) (hn : n ≠ 0) :
    v2 (2 * n) = v2 n + 1 := by
  unfold v2
  have hnI : (n : Int) ≠ 0 := by exact_mod_cast hn
  simpa [Nat.cast_mul] using Int.trailingZeros_two_mul hnI

/-- The affine slopes have a one-bit valuation offset. -/
def slopeInvariant (uA dA : Nat) : Prop :=
  0 < uA ∧ 0 < dA ∧ v2 dA = v2 uA + 1

theorem initial_slopeInvariant (r : Nat) :
    slopeInvariant (initial r).uA (initial r).dA := by
  unfold slopeInvariant initial
  constructor
  · norm_num
  constructor
  · norm_num
  · have h : 196608 = 2 * 98304 := by norm_num
    rw [h]
    exact v2_two_mul 98304 (by norm_num)

/-- An F child lowers the u-slope valuation by exactly one and
preserves the one-bit offset. -/
theorem fChild_slopeInvariant (f : Affine)
    (hInv : slopeInvariant f.uA f.dA)
    (hEven : f.uA % 2 = 0) :
    slopeInvariant (fChild f).uA (fChild f).dA := by
  rcases hInv with ⟨huPos, hdPos, hval⟩
  let k := v2 f.uA
  let uo := oddQuotient f.uA
  let do := oddQuotient f.dA
  have hU : (f.uA : Int) = uo <<< k :=
    reconstruct f.uA (Nat.ne_of_gt huPos)
  have hD : (f.dA : Int) = do <<< (k + 1) := by
    simpa [hval] using reconstruct f.dA (Nat.ne_of_gt hdPos)
  have hUodd : uo % 2 = 1 :=
    oddQuotient_odd f.uA (Nat.ne_of_gt huPos)
  have hDodd : do % 2 = 1 :=
    oddQuotient_odd f.dA (Nat.ne_of_gt hdPos)
  have hsum :
      ((f.dA + 3 * f.uA : Nat) : Int) =
        (2 * do + 3 * uo) <<< k := by
    calc
      ((f.dA + 3 * f.uA : Nat) : Int) =
          (do <<< (k + 1)) + 3 * (uo <<< k) := by
            simp only [Nat.cast_add, Nat.cast_mul]
            rw [hD, hU]
      _ = (2 * do + 3 * uo) <<< k := by
            rw [Int.shiftLeft_eq, Int.shiftLeft_eq, Int.shiftLeft_eq]
            rw [Nat.pow_succ]
            ring
  have hCoeffOdd : (2 * do + 3 * uo) % 2 = 1 := by omega
  have hCoeffNe : 2 * do + 3 * uo ≠ 0 := by omega
  have hCoeffV : Int.trailingZeros (2 * do + 3 * uo) = 0 :=
    Int.trailingZeros_eq_zero_of_mod_eq hCoeffOdd
  have hSumV : v2 (f.dA + 3 * f.uA) = k := by
    unfold v2
    rw [hsum, Int.trailingZeros_shiftLeft hCoeffNe, hCoeffV]
    simp
  have hHalfNe : f.uA / 2 ≠ 0 := by omega
  have hDouble : 2 * (f.uA / 2) = f.uA := by omega
  have hHalfV : v2 (f.uA / 2) + 1 = k := by
    calc
      v2 (f.uA / 2) + 1 =
          v2 (2 * (f.uA / 2)) := by
            symm
            exact v2_two_mul (f.uA / 2) hHalfNe
      _ = v2 f.uA := by rw [hDouble]
      _ = k := rfl
  unfold slopeInvariant fChild
  simp only
  exact ⟨by omega, by omega, by omega⟩

end BB429Branch29Parametric

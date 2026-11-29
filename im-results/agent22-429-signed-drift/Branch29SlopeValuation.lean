import Init.Data.Dyadic.Basic
import Init.Data.Int.Bitwise.Lemmas
import Init.Data.Nat.Bitwise.Lemmas

/-!
# 2-adic slope invariant for branch-29 affine families

The maps below are exactly the (uA,dA) slope projections of F, EF and SF
in agent33's Branch29ParametricSignedTree.lean.  The parameter intercepts
do not enter these identities.
-/

namespace BB429Branch29Slope

structure SlopePair where
  uA : Nat
  dA : Nat
deriving Repr, DecidableEq

/-- Initial affine-family slope. -/
def initialSlope : SlopePair := ⟨98304, 196608⟩

/-- Slope projection of the F child. -/
def fSlope (s : SlopePair) : SlopePair :=
  ⟨s.uA / 2, s.dA + 3 * s.uA⟩

/-- Common slope projection of the EF and SF children. -/
def pairSlope (s : SlopePair) : SlopePair :=
  ⟨s.uA + s.dA / 8, s.dA / 4⟩

/-- The 2-adic valuation on naturals. -/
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
  simpa [Int.natCast_mul] using Int.trailingZeros_two_mul hnI

/-- The affine slopes have a one-bit valuation offset. -/
def slopeInvariant (s : SlopePair) : Prop :=
  0 < s.uA ∧ 0 < s.dA ∧ v2 s.dA = v2 s.uA + 1

theorem initial_slopeInvariant :
    slopeInvariant initialSlope := by
  unfold slopeInvariant initialSlope
  constructor
  · norm_num
  constructor
  · norm_num
  · have h : 196608 = 2 * 98304 := by norm_num
    rw [h]
    exact v2_two_mul 98304 (by norm_num)

/-- An F child lowers the u-slope valuation by exactly one and
preserves the one-bit offset. -/
theorem fSlope_invariant (s : SlopePair)
    (hInv : slopeInvariant s)
    (hEven : s.uA % 2 = 0) :
    slopeInvariant (fSlope s) := by
  rcases hInv with ⟨huPos, hdPos, hval⟩
  let k := v2 s.uA
  let uo := oddQuotient s.uA
  let do := oddQuotient s.dA
  have hU : (s.uA : Int) = uo <<< k :=
    reconstruct s.uA (Nat.ne_of_gt huPos)
  have hD : (s.dA : Int) = do <<< (k + 1) := by
    simpa [hval] using reconstruct s.dA (Nat.ne_of_gt hdPos)
  have hUodd : uo % 2 = 1 :=
    oddQuotient_odd s.uA (Nat.ne_of_gt huPos)
  have hDodd : do % 2 = 1 :=
    oddQuotient_odd s.dA (Nat.ne_of_gt hdPos)
  have hsum :
      ((s.dA + 3 * s.uA : Nat) : Int) =
        (2 * do + 3 * uo) <<< k := by
    calc
      ((s.dA + 3 * s.uA : Nat) : Int) =
          (do <<< (k + 1)) + 3 * (uo <<< k) := by
            simp only [Int.natCast_add, Int.natCast_mul]
            rw [hD, hU]
      _ = (2 * do + 3 * uo) <<< k := by
            have h1 : do <<< (k + 1) = (2 * do) <<< k := by
              rw [Int.shiftLeft_succ]
              calc
                (do <<< k) * 2 = 2 * (do <<< k) := by ring
                _ = (2 * do) <<< k := by
                  symm
                  exact Int.mul_shiftLeft 2 do k
            have h2 : 3 * (uo <<< k) = (3 * uo) <<< k := by
              symm
              exact Int.mul_shiftLeft 3 uo k
            rw [h1, h2]
            symm
            exact Int.add_shiftLeft (2 * do) (3 * uo) k
  have hCoeffOdd : (2 * do + 3 * uo) % 2 = 1 := by omega
  have hCoeffNe : 2 * do + 3 * uo ≠ 0 := by omega
  have hCoeffV : Int.trailingZeros (2 * do + 3 * uo) = 0 :=
    Int.trailingZeros_eq_zero_of_mod_eq hCoeffOdd
  have hSumV : v2 (s.dA + 3 * s.uA) = k := by
    unfold v2
    rw [hsum, Int.trailingZeros_shiftLeft hCoeffNe, hCoeffV]
    simp
  have hHalfNe : s.uA / 2 ≠ 0 := by omega
  have hDouble : 2 * (s.uA / 2) = s.uA := by omega
  have hHalfV : v2 (s.uA / 2) + 1 = k := by
    calc
      v2 (s.uA / 2) + 1 =
          v2 (2 * (s.uA / 2)) := by
            symm
            exact v2_two_mul (s.uA / 2) hHalfNe
      _ = v2 s.uA := by rw [hDouble]
      _ = k := rfl
  unfold slopeInvariant fSlope
  simp only
  exact ⟨by omega, by omega, by omega⟩

/-- If the slope invariant holds and v₂(uA)≥2, then dA is divisible by 8. -/
theorem dA_divisible_eight (s : SlopePair)
    (hInv : slopeInvariant s)
    (hk : 2 ≤ v2 s.uA) :
    8 ∣ s.dA := by
  rcases hInv with ⟨huPos, hdPos, hval⟩
  let k := v2 s.uA
  let do := oddQuotient s.dA
  have hD : (s.dA : Int) = do <<< (k + 1) := by
    simpa [hval] using reconstruct s.dA (Nat.ne_of_gt hdPos)
  have hpow : (2 : Int) ^ (k + 1) = 8 * (2 : Int) ^ (k - 2) := by
    have hkEq : k + 1 = (k - 2) + 3 := by omega
    rw [hkEq, pow_add]
    norm_num
  have hDivInt : (8 : Int) ∣ (s.dA : Int) := by
    rw [hD, Int.shiftLeft_eq, hpow]
    refine ⟨do * (2 : Int) ^ (k - 2), ?_⟩
    ring
  exact_mod_cast hDivInt

/-- An EF or SF child lowers the u-slope valuation by exactly two
and preserves the one-bit offset. -/
theorem pairSlope_invariant (s : SlopePair)
    (hInv : slopeInvariant s)
    (hk : 2 ≤ v2 s.uA)
    (hDiv8 : s.dA % 8 = 0) :
    slopeInvariant (pairSlope s) := by
  rcases hInv with ⟨huPos, hdPos, hval⟩
  let k := v2 s.uA
  let uo := oddQuotient s.uA
  let do := oddQuotient s.dA
  have hU : (s.uA : Int) = uo <<< k :=
    reconstruct s.uA (Nat.ne_of_gt huPos)
  have hD : (s.dA : Int) = do <<< (k + 1) := by
    simpa [hval] using reconstruct s.dA (Nat.ne_of_gt hdPos)
  have hUodd : uo % 2 = 1 :=
    oddQuotient_odd s.uA (Nat.ne_of_gt huPos)
  have hDodd : do % 2 = 1 :=
    oddQuotient_odd s.dA (Nat.ne_of_gt hdPos)
  have hDiv8Nat : 8 ∣ s.dA := Nat.dvd_of_mod_eq_zero hDiv8
  have hDdiv8 :
      ((s.dA / 8 : Nat) : Int) = do <<< (k - 2) := by
    have hNat : s.dA >>> 3 = s.dA / 8 := by
      rw [Nat.shiftRight_eq_div_pow]
      norm_num
    calc
      ((s.dA / 8 : Nat) : Int) =
          ((s.dA >>> 3 : Nat) : Int) := by rw [hNat]
      _ = (s.dA : Int) >>> 3 := by simp
      _ = (do <<< (k + 1)) >>> 3 := by rw [hD]
      _ = do <<< (k - 2) := by
            rw [Int.shiftLeft_shiftRight_eq_shiftLeft_of_le (by omega : 3 ≤ k + 1)]
            congr 1
            omega
  have hDdiv4 :
      ((s.dA / 4 : Nat) : Int) = do <<< (k - 1) := by
    have hNat : s.dA >>> 2 = s.dA / 4 := by
      rw [Nat.shiftRight_eq_div_pow]
      norm_num
    calc
      ((s.dA / 4 : Nat) : Int) =
          ((s.dA >>> 2 : Nat) : Int) := by rw [hNat]
      _ = (s.dA : Int) >>> 2 := by simp
      _ = (do <<< (k + 1)) >>> 2 := by rw [hD]
      _ = do <<< (k - 1) := by
            rw [Int.shiftLeft_shiftRight_eq_shiftLeft_of_le (by omega : 2 ≤ k + 1)]
            congr 1
            omega
  have hUshift : uo <<< k = (4 * uo) <<< (k - 2) := by
    have hkEq : k = (k - 2) + 2 := by omega
    rw [hkEq, Int.shiftLeft_add, Int.shiftLeft_succ, Int.shiftLeft_succ]
    calc
      ((uo <<< (k - 2)) * 2) * 2 =
          4 * (uo <<< (k - 2)) := by ring
      _ = (4 * uo) <<< (k - 2) := by
        symm
        exact Int.mul_shiftLeft 4 uo (k - 2)
  have hsum :
      ((s.uA + s.dA / 8 : Nat) : Int) =
        (4 * uo + do) <<< (k - 2) := by
    calc
      ((s.uA + s.dA / 8 : Nat) : Int) =
          (uo <<< k) + (do <<< (k - 2)) := by
            simp only [Int.natCast_add]
            rw [hU, hDdiv8]
      _ = (4 * uo + do) <<< (k - 2) := by
            rw [hUshift]
            symm
            exact Int.add_shiftLeft (4 * uo) do (k - 2)
  have hCoeffOdd : (4 * uo + do) % 2 = 1 := by omega
  have hCoeffNe : 4 * uo + do ≠ 0 := by omega
  have hCoeffV : Int.trailingZeros (4 * uo + do) = 0 :=
    Int.trailingZeros_eq_zero_of_mod_eq hCoeffOdd
  have hUPrimeV : v2 (s.uA + s.dA / 8) = k - 2 := by
    unfold v2
    rw [hsum, Int.trailingZeros_shiftLeft hCoeffNe, hCoeffV]
    simp
  have hDOddNe : do ≠ 0 := by omega
  have hDOddV : Int.trailingZeros do = 0 :=
    Int.trailingZeros_eq_zero_of_mod_eq hDodd
  have hDPrimeV : v2 (s.dA / 4) = k - 1 := by
    unfold v2
    rw [hDdiv4, Int.trailingZeros_shiftLeft hDOddNe, hDOddV]
    simp
  have hD4Pos : 0 < s.dA / 4 := by
    rcases hDiv8Nat with ⟨q, hq⟩
    rw [hq]
    omega
  unfold slopeInvariant pairSlope
  simp only
  exact ⟨by omega, hD4Pos, by omega⟩

/-- EF and SF have the same slope projection, so the pair lemma
applies to both transformations. -/
theorem efSlope_invariant (s : SlopePair)
    (hInv : slopeInvariant s)
    (hk : 2 ≤ v2 s.uA)
    (hDiv8 : s.dA % 8 = 0) :
    slopeInvariant (pairSlope s) :=
  pairSlope_invariant s hInv hk hDiv8

theorem sfSlope_invariant (s : SlopePair)
    (hInv : slopeInvariant s)
    (hk : 2 ≤ v2 s.uA)
    (hDiv8 : s.dA % 8 = 0) :
    slopeInvariant (pairSlope s) :=
  pairSlope_invariant s hInv hk hDiv8

end BB429Branch29Slope

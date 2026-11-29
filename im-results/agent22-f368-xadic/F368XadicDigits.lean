import F368PolyDynamics
namespace F368
namespace XadicDigits

/-- The coefficient of X^0 in P(1+X), where X=1+z. -/
def digit0 (P : Nat) : Bool := polyParity P

/-- The coefficient of X^1 in P(1+X), obtained after removing digit0. -/
def digit1 (P : Nat) : Bool :=
  polyParity (divX (P ^^^ (digit0 P).toNat))

/-- Parity of the appended block word, i.e. its value at z=1. -/
theorem polyParity_polyValue_zero (v : List Bool) :
    polyParity (polyValue 0 v) = blockParity false v := by
  induction v using snocInduction with
  | h0 => simp [polyValue, blockParity, polyParity_zero]
  | h v b ih =>
      rw [polyValue_append]
      change polyParity ((polyValue 0 v <<< 1) ^^^ b.toNat) =
        blockParity false (v ++ [b])
      rw [polyParity_xor, polyParity_shift, ih, polyParity_bit]
      simp [blockParity, List.foldl_append]

/-- The parity of the quotient in one polynomial phase is the XOR of
    the first two X-adic digits. -/
theorem divX_numerator_parity (P : Nat) :
    polyParity (divX (polyNumerator P)) = digit1 P ^^ digit0 P := by
  cases h : polyParity P with
  | false => simp [polyNumerator, polyPhase, digit0, digit1, h]
  | true =>
      have hdiv1 : divX 1 = 0 := by decide
      have hd : digit1 P = polyParity (divX P) := by
        simp [digit1, digit0, h, divX_xor, hdiv1]
      have hn : polyNumerator P = (P <<< 1) ^^^ 1 := by
        simp [polyNumerator, polyPhase, h]
      rw [hn, divX_xor, divX_shift, hdiv1, Nat.xor_zero, polyParity_xor, h, hd]
      simp [Bool.xor_comm]

/-- Exact one-step X-adic phase update. If the suffix rule appends v,
    the next phase is p XOR a_1 XOR parity(v). -/
theorem polyPhase_step_code (P : Nat) (v : List Bool) :
    polyPhase ((divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v) =
      polyPhase P ^^ digit1 P ^^ blockParity false v := by
  unfold polyPhase
  rw [polyParity_xor, polyParity_shift, divX_numerator_parity, polyParity_polyValue_zero]
  cases h0 : polyParity P <;> cases h1 : digit1 P <;>
    cases hv : blockParity false v <;> simp [h0, h1, hv]

#print axioms polyParity_polyValue_zero
#print axioms divX_numerator_parity
#print axioms polyPhase_step_code

end XadicDigits
end F368

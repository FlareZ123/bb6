import F368AAClean
namespace F368
namespace AAClean

open NestedFatal (word B C)
open ValuationHazard (AA InnerPath valuation_hazard)

/-- Multiplication by d preserves evaluation at z=1. -/
theorem aaD_parity (P : Nat) : polyParity (aaD P) = polyParity P := by
  rw [aaD,polyParity_xor,polyParity_mulX,polyParity_shift]
  cases polyParity P <;> rfl

/-- Cancellation of d in X-adic divisibility, using d(1)=1.  This
    avoids a polynomial-ring library or an unchecked division operation. -/
theorem aaD_divisible (n P K : Nat) (h : aaD P = mulXPow n K) :
    ∃ G, P = mulXPow n G ∧ aaD G = K := by
  induction n generalizing P with
  | zero => exact ⟨P,rfl,by simpa [mulXPow] using h⟩
  | succ n ih =>
    have hp : polyParity P = false := by
      rw [← aaD_parity P,h,mulXPow,polyParity_mulX]
    have hP : mulX (divX P) = P := by
      rw [mulX_divX,hp]
      simp only [Bool.toNat_false,Nat.xor_zero]
    have hG : aaD (divX P) = mulXPow n K := by
      apply mulX_injective
      calc
        mulX (aaD (divX P)) = aaD (mulX (divX P)) := (aaD_mulX _).symm
        _ = aaD P := by rw [hP]
        _ = mulX (mulXPow n K) := h
    obtain ⟨G,hG',hK⟩ := ih (divX P) hG
    refine ⟨G,?_,hK⟩
    rw [← hP,hG']
    rfl

/-- Every clean precursor cylinder of a certified inner hazard is itself
    fatal, with all block prefix lengths and all odd quotients quantified.
    The two equalities are in the bit encoding of F2[z]. -/
theorem clean_precursor_hazard
    (j k : Nat) (w u v : List Bool) (l : Tape) (H K : Nat)
    (hpath : InnerPath k AA (word u (pre C (word v (pre C l)))))
    (hw : aaW (polyWord w) = mulXPow j H)
    (hH : polyParity H = true)
    (hK : ((H <<< (2*j)) ^^^ 1) = mulXPow (k+1) K)
    (hodd : polyParity K = true) :
    ∃ n, run n (a (word w AA) blank) = none := by
  obtain ⟨w',t,ht,_,hr⟩ := exact_clean_source w j H hw hH
  have hd : aaD (polyWord w') = mulXPow (k+1) K := by
    calc
      aaD (polyWord w') = aaW (polyWord w') ^^^ 1 := by
        rw [aaW,xor_cancel_right]
      _ = mulXPow (k+1) K := by rw [hr,hK]
  obtain ⟨G,hG,hD⟩ := aaD_divisible (k+1) (polyWord w') K hd
  have hGo : polyParity G = true := by rw [← aaD_parity G,hD,hodd]
  obtain ⟨s,hs⟩ := valuation_hazard k u v w' l G hpath hG hGo
  exact ⟨t+s,by rw [run_add,ht]; exact hs⟩

#print axioms aaD_divisible
#print axioms clean_precursor_hazard
end AAClean
end F368

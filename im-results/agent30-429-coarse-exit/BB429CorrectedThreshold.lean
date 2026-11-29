import BB429CorrectedLeading
namespace BB429.DoubleResonance

def correctedBudget (b k : Nat) : Int := 6100*(k:Int)+1300*(b:Int)+8800

/-- The two corrected error thresholds, once satisfied at one first
    exponent, remain satisfied at all larger first exponents. -/
theorem corrected_budget_propagates (b cut k : Nat) (g h : Int)
    (hh : 0<h) (hk : cut≤k)
    (hr : 100*correctedBudget b cut≤243*(4:Int)^(cut+b))
    (hg : 8*correctedBudget b cut*h<81*(4:Int)^(cut+b)*g) :
    100*correctedBudget b k≤243*(4:Int)^(k+b) ∧
      8*correctedBudget b k*h<81*(4:Int)^(k+b)*g := by
  have hh' (d : Nat) : 100*correctedBudget b (cut+d)≤243*(4:Int)^(cut+d+b) ∧
      8*correctedBudget b (cut+d)*h<81*(4:Int)^(cut+d+b)*g := by
    induction d with
    | zero => simpa using And.intro hr hg
    | succ d ih =>
      have hs : correctedBudget b (cut+(d+1))≤4*correctedBudget b (cut+d) := by unfold correctedBudget; omega
      have hs' := Int.mul_le_mul_of_nonneg_right hs (show 0≤h by omega)
      rw [show cut+(d+1)+b=cut+d+b+1 by omega,Int.pow_succ]
      constructor <;> grind +ring
  have hp := hh' (k-cut)
  rw [show cut+(k-cut)=k by omega] at hp
  exact hp

#print axioms corrected_budget_propagates
end BB429.DoubleResonance

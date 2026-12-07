import Lean
namespace BB6.Agent2F321ArbitraryLeading
private theorem scale_large (k : Nat) : 504*k+444 < 2^(24*k+21) := by
  have hp : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+21≤24*k+21 by omega)
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at h
  omega

/-- Two consecutive Far moves from a low leading scale cost an
exponential number of Far packets before the dangerous target. -/
theorem low_leading_cost {k j a d A D : Nat}
    (hw : d+3≤4*2^(24*k+21))
    (hf : 3*(4*a+6)+3≤d-3*a)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D)
    (hupper : A+D≤a+d+(24*k+27)*j) :
    2^(24*k+21)<4*((24*k+27)*j) := by
  have hsmall := scale_large k
  have hf' : 15*a+21≤d := by omega
  have h0 : 15*(a+d+5)≤64*2^(24*k+21)+6 := by omega
  have h1 : 32*2^(24*k+21)≤7*(A+D+5)+84*k+74 := by omega
  omega

/-- The high leading scale forbids a High immediately after
the first Far, even if the remaining packet count is unbounded. -/
theorem high_leading_no_high {k a d A D : Nat}
    (hw : 8*2^(24*k+21)≤d+3)
    (hfar : 3*a+3≤d)
    (hcap : 7*(A+D+5)<64*2^(24*k+21))
    (hrank : a+d≤A+D) :
    ¬ ((d-3*a)+2≤4*a+6) := by
  intro hh
  omega

#print axioms low_leading_cost
#print axioms high_leading_no_high
end BB6.Agent2F321ArbitraryLeading

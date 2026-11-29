import SignedOddSource

namespace CascadeFastReturn

open CascadeBitSweep
open Agent7EvenParentFatal

/-- After a primary-resonance restart with exponent a and |b|≤3q²,
    every later authentic odd-streak direct fatality forces the original
    level-k precision to be paid for by the entire subsequent mixed budget.
    The relations a+t=k+3 and 2^t≤q are the exact resonance identities. -/
theorem primary_resonance_odd_streak_direct_bound
    {start endH H W a k t q : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (C b : Int)
    (h0 : 2*(start:Int)+5 = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hb : b.natAbs ≤ 3*q^2)
    (hq : 2^t ≤ q) (haeq : a+t=k+3)
    (haL : a ≤ firstFailIndex endH+3)
    (hf : fatalAt endH) :
    let L := firstFailIndex endH
    let U := max (3*q^2) (6*(2*L+5))
    2^(k+3) ≤ q*W*((U+(2*L+5))*(2*L+6)) := by
  let L := firstFailIndex endH
  let U := max (3*q^2) (6*(2*L+5))
  have hU : b.natAbs ≤ U := Nat.le_trans hb (Nat.le_max_left _ _)
  have hvU : 6*(2*L+5) ≤ U := Nat.le_max_right _ _
  have hbudget := signed_source_direct_budget hs ha C b U h0 hC3 hb3
    hU hvU haL hf
  calc
    2^(k+3) = 2^a*2^t := by rw [←Nat.pow_add, haeq]
    _ ≤ (W*((U+(2*L+5))*(2*L+6)))*q :=
      Nat.mul_le_mul hbudget hq
    _ = q*W*((U+(2*L+5))*(2*L+6)) := by ac_rfl

/-- The same primary-resonance lower bound applies when the odd streak is
    followed by any same-level block and one final even fatal exit. -/
theorem primary_resonance_odd_streak_even_bound
    {start endH H W a k t q z v r : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (C b : Int)
    (h0 : 2*(start:Int)+5 = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hb : b.natAbs ≤ 3*q^2)
    (hq : 2^t ≤ q) (haeq : a+t=k+3)
    (haL : a ≤ firstFailIndex endH+4)
    (htail : SameLevelPath (firstFailIndex endH) endH z r)
    (hz : bitOutcome z=some v)
    (hv : firstFailIndex v=firstFailIndex endH+1)
    (hf : fatalAt v) :
    let L := firstFailIndex endH
    let U := max (3*q^2) (6*(2*L+5))
    2^(k+3) ≤ q*W*((U+(2*L+5))*(2*L+6)) := by
  let L := firstFailIndex endH
  let U := max (3*q^2) (6*(2*L+5))
  have hU : b.natAbs ≤ U := Nat.le_trans hb (Nat.le_max_left _ _)
  have hvU : 6*(2*L+5) ≤ U := Nat.le_max_right _ _
  have hbudget := signed_source_even_budget hs ha C b U h0 hC3 hb3
    hU hvU haL htail hz hv hf
  calc
    2^(k+3) = 2^a*2^t := by rw [←Nat.pow_add, haeq]
    _ ≤ (W*((U+(2*L+5))*(2*L+6)))*q :=
      Nat.mul_le_mul hbudget hq
    _ = q*W*((U+(2*L+5))*(2*L+6)) := by ac_rfl

/-- A strict upper bound on the post-resonance mixed budget excludes both
    possible fatal tails. -/
theorem primary_resonance_odd_streak_no_direct_fatal
    {start endH H W a k t q : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (C b : Int)
    (h0 : 2*(start:Int)+5 = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hb : b.natAbs ≤ 3*q^2)
    (hq : 2^t ≤ q) (haeq : a+t=k+3)
    (haL : a ≤ firstFailIndex endH+3)
    (hf : fatalAt endH)
    (hsmall : q*W*((max (3*q^2) (6*(2*firstFailIndex endH+5)) +
      (2*firstFailIndex endH+5))*(2*firstFailIndex endH+6)) < 2^(k+3)) :
    False := by
  have h := primary_resonance_odd_streak_direct_bound hs ha C b h0
    hC3 hb3 hb hq haeq haL hf
  simpa using (Nat.not_lt_of_ge h hsmall)

#print axioms primary_resonance_odd_streak_direct_bound
#print axioms primary_resonance_odd_streak_even_bound
#print axioms primary_resonance_odd_streak_no_direct_fatal

/-- The corresponding strict-budget exclusion for a final even exit. -/
theorem primary_resonance_odd_streak_no_even_fatal
    {start endH H W a k t q z v r : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (C b : Int)
    (h0 : 2*(start:Int)+5 = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hb : b.natAbs ≤ 3*q^2)
    (hq : 2^t ≤ q) (haeq : a+t=k+3)
    (haL : a ≤ firstFailIndex endH+4)
    (htail : SameLevelPath (firstFailIndex endH) endH z r)
    (hz : bitOutcome z=some v)
    (hv : firstFailIndex v=firstFailIndex endH+1)
    (hf : fatalAt v)
    (hsmall : q*W*((max (3*q^2) (6*(2*firstFailIndex endH+5)) +
      (2*firstFailIndex endH+5))*(2*firstFailIndex endH+6)) < 2^(k+3)) :
    False := by
  have h := primary_resonance_odd_streak_even_bound hs ha C b h0
    hC3 hb3 hb hq haeq haL htail hz hv hf
  simpa using (Nat.not_lt_of_ge h hsmall)

#print axioms primary_resonance_odd_streak_no_even_fatal

end CascadeFastReturn

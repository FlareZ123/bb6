import OddStreakSource
import SignedOddSourceCast

namespace CascadeFastReturn

open Agent7EvenParentFatal
open BB6.Agent10.SignedDyadic

/-- A genuine sequence of odd level exits is an exact signed affine chain.
    This bridge is independent of the sign of the initial residue. -/
theorem source_odd_streak_signed_chain
    {start endH H W a L : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (hL : firstFailIndex endH ≤ L) :
    OddChain a (2*L+5) ((2*start+5 : Nat) : Int)
      ((2*endH+5 : Nat) : Int) H W :=
  ofNatChain (source_odd_streak_budget_chain hs ha hL)

/-- Arbitrarily many authentic odd level exits, starting from either a
    positive or negative 3-divisible signed remainder, force the exact mixed
    precision lower bound if their final reset is directly fatal. -/
theorem source_odd_streak_signed_no_direct
    {start endH H W a L : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (hL : firstFailIndex endH ≤ L)
    (C b : Int) (U : Nat)
    (h0 : ((2*start+5 : Nat) : Int) = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hU : b.natAbs ≤ U) (hvU : 6*(2*L+5) ≤ U)
    (haL : a ≤ L+3)
    (hf : ((2*endH+5 : Nat) : Int) + 2*(L:Int)+3 =
      (2:Int)^(L+3)) :
    2^a ≤ W*((U+(2*L+5))*(2*L+6)) :=
  natChain_direct (source_odd_streak_budget_chain hs ha hL)
    h0 hC3 hb3 hU hvU haL hf

/-- The corresponding arbitrary-length result for a final even exit after
    any same-level reset block. -/
theorem source_odd_streak_signed_no_even_tail
    {start endH H W a L w : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (hL : firstFailIndex endH ≤ L)
    (C b : Int) (U : Nat)
    (h0 : ((2*start+5 : Nat) : Int) = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hU : b.natAbs ≤ U) (hvU : 6*(2*L+5) ≤ U)
    (haL : a ≤ L+4)
    (hf : ((2*endH+5 : Nat) : Int) + (2:Int)^w*(2*L+5) =
      (2:Int)^(L+4)+(2*L+5)) :
    2^a ≤ W*((U+(2*L+5))*(2*L+6)) :=
  natChain_even (source_odd_streak_budget_chain hs ha hL)
    h0 hC3 hb3 hU hvU haL hf

/-- If the mixed budget is strictly below the starting dyadic precision,
    the final authentic odd-streak reset retains an exact signed
    3-divisible remainder with the same strict fatal-separation margin.
    In particular this remains valid after a primary resonance has made
    the remainder negative. -/
theorem source_odd_streak_signed_residue
    {start endH H W a L : Nat}
    (hs : SourceOddStreak start endH H W)
    (ha : a ≤ firstFailIndex start + 4)
    (hL : firstFailIndex endH ≤ L)
    (C b : Int) (U : Nat)
    (h0 : ((2*start+5 : Nat) : Int) = (2:Int)^a*C+b)
    (hC3 : (3:Int) ∣ C) (hb3 : (3:Int) ∣ b)
    (hU : b.natAbs ≤ U) (hvU : 6*(2*L+5) ≤ U)
    (hUpos : 0 < U)
    (hgap : W*((U+(2*L+5))*(2*L+6)) < 2^a) :
    ∃ a' C' b' : Nat × Int × Int,
      a'.1 ≤ a ∧
      ((2*endH+5 : Nat) : Int) = (2:Int)^a'.1*a'.2.1+a'.2.2 ∧
      (3:Int) ∣ a'.2.1 ∧ (3:Int) ∣ a'.2.2 ∧
      (a'.2.2.natAbs+(2*L+5))*(2*L+6) < 2^a'.1 := by
  exact chain_residue (source_odd_streak_signed_chain hs ha hL)
    C b U h0 hC3 hb3 hU hvU hUpos hgap

#print axioms source_odd_streak_signed_chain
#print axioms source_odd_streak_signed_no_direct
#print axioms source_odd_streak_signed_no_even_tail
#print axioms source_odd_streak_signed_residue

end CascadeFastReturn

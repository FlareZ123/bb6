import E4B2Cover
import ExtraFARB2I1
import ExtraFARB2I7
import E4B2CounterRoot

namespace BB6.Agent48E4B2Full
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cap : Nat := 2^677300

theorem cap_ge_pow132 : 2^132 ≤ cap :=
  Nat.pow_le_pow_right (by decide) (by decide)

theorem cap_ge_small : 19721 ≤ cap :=
  Nat.le_trans (by decide +kernel : 19721 ≤ 2^132) cap_ge_pow132

/-- Bind all four incoming witnesses to the exact receiving roster.
    This check does not trust a residual index, witness filename, or recipe order. -/
theorem roster_exact : BB6.Agent48E4B2.residualCodes =
    [#[8,14,11,2,17,13,11,23,4,25,2,10],
     #[8,6,11,2,17,13,11,21,4,25,2,2],
     #[8,14,11,2,17,13,11,20,4,23,25,9],
     #[8,22,11,2,17,13,11,8,4,25,14,2]] := by decide +kernel

theorem never_weighted (m : Machine) (hn : NeverHalts m) : WeightedBound cap m :=
  ordinary_weighted cap 19716 cap_ge_small m (Or.inl hn)

theorem residual_weighted (ds : Array Nat)
    (hd : ds ∈ BB6.Agent48E4B2.residualCodes) (m : Machine)
    (hp : compatible (fromCodes ds) m) : WeightedBound cap m := by
  rw [roster_exact] at hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact never_weighted m (BB6.Agent48ExtraFARB2I1.never m hp)
  · exact BB6.Agent48E4B2Counter.weighted cap (Nat.le_refl _) m hp
  · exact never_weighted m (BB6.Agent48ExtraFARB2I7.never m hp)
  · exact BB6.Agent48E4B2Index8.weighted cap
      (Nat.le_trans (by decide +kernel : BB6.Agent48E4B2Index8.firstHole+6 ≤ 2^132)
        cap_ge_pow132) m hp

/-- The receiving conditional tree uses a small clock. Its four residuals
    have independent (possibly much larger) certified bounds. On a
    counterexample to the common bound, none of the four can be compatible.
    This avoids replaying any first-hole tree at an astronomical clock. -/
theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4) (hq : m (1,true) = decode 2) :
    WeightedBound cap m := by
  by_cases hg : WeightedBound cap m
  · exact hg
  · have hr : ResidualH 19716 BB6.Agent48E4B2.residualCodes m := by
      intro ds hd hp
      exact False.elim (hg (residual_weighted ds hd m hp))
    have hc := BB6.Agent48E4B2.source_weighted_conditional m hm he hq hr
    intro k d hk hd
    exact Nat.le_trans (hc k d hk hd) cap_ge_small

#print axioms roster_exact
#print axioms residual_weighted
#print axioms source_weighted
end BB6.Agent48E4B2Full

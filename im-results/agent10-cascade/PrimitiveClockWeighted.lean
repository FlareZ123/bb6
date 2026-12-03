import ChampionScoreWindow
import SparseBlankDelay
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage BB6.Agent13BlankDelay

/-- The sole halting completion of the #746 cylinder has no incoming
    blank-preserving path to its initial state, other than length zero. -/
theorem exact_delays : delays (zeroNext machine) 0 = [0] := by decide

theorem weighted_oneHole {K B : Nat} (hc : LateFatalExcluded K) (hB : scoreEnvelope K≤B) :
    Cover (WeightedBound B) oneHole := by
  apply Cover.leaf
  intro m hm n d hh hd
  by_cases hs : m (3,false)=none
  · have he := oneHole_default m hm hs
    subst m
    rw [exact_delays] at hd
    have hd0 : d=0 := by simpa using hd
    have h := literal_score_bound hc hB n hh
    omega
  · have hnever := never_of_no_halt_rows m (oneHole_no_halt_else m hm hs)
    have h := hnever (n+1)
    rw [hh.2] at h
    contradiction

/-- Sufficient final-stage comparison, with the remaining arithmetic reachability
    obligation explicit. The other 24 completions are handled by totality. -/
theorem weighted_champion_window {A B C : Nat} (ha : 63≤A) (hb : B=BB6ChampionArithmetic.nextRight A)
    (hc : 6*4^B≤C) (hx : LateFatalExcluded (B-(A+4)/2)) : Cover (WeightedBound C) oneHole := by
  subst B
  exact weighted_oneHole hx (Nat.le_trans (BB6.Agent10.ChampionWindow.safe_window A ha) hc)

#print axioms exact_delays
#print axioms weighted_oneHole
#print axioms weighted_champion_window
end BB6.Agent10.PrimitiveClock

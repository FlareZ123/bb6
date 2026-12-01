import G16WeightedLeaves
import G16Dominance
import G16ChampionCutoff
import G16CrossModels
import G16DepthChampion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16AllOriginal
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath BB6.Agent19HardRoot BB6.Agent47WeightedHalt G16CountedFamily G16OrbitBridge
open G16Bridge G16AllRules G16LiteralRoutes G16WeightedLeaves G16Dominance
open G16ChampionCutoff G16ClockBound BB6ChampionArithmetic

def Covers (B : Nat) : Prop :=
  ∀ p ∈ leaves, Cover (WeightedBound B) p

private theorem score1 {c : Clock} (hc : ClockLE c upper1) (D B : Nat)
    (hd : D≤1) (h : ScoreCondition slow false 0 B) :
    ScoreCondition c true D B := by
  intro n hs hb
  have h0 := h n hs hb
  have h1 := fam1_score_le hc n D hs hd
  omega

private theorem score2 {c : Clock} (hc : ClockLE c upper2) (B : Nat)
    (h : ScoreCondition slow false 0 B) :
    ScoreCondition c false 0 B := by
  intro n hs hb
  have h0 := h n hs hb
  have h1 := fam2_score_le hc n
  omega

private theorem scoreDirect {c : Clock} (hc : ClockLE c slow) (B : Nat)
    (h : ScoreCondition slow false 0 B) :
    ScoreCondition c false 0 B := by
  intro n hs hb
  have h0 := h n hs hb
  have h1 := time_mono hc false (n+1)
  omega

/-- All sixteen source leaves reduce exactly to the slowest actual clock. -/
theorem covers_iff_slow (B : Nat) :
    Covers B ↔ ScoreCondition slow false 0 B := by
  constructor
  · intro h
    exact (cover10_iff_score B).mp (h _ (by simp [leaves]))
  · intro h p hp
    simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (cover01_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover02_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover03_iff_score B).mpr (score1 (by constructor <;> decide) 1 B (by decide) h)
    · exact (cover04_iff_score B).mpr (score1 (by constructor <;> decide) 1 B (by decide) h)
    · exact (cover05_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover06_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover07_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover08_iff_score B).mpr (scoreDirect (by constructor <;> decide) B h)
    · exact (cover09_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover10_iff_score B).mpr (scoreDirect (by constructor <;> decide) B h)
    · exact (cover11_iff_score B).mpr (score1 (by constructor <;> decide) 0 B (by decide) h)
    · exact (cover12_iff_score B).mpr (scoreDirect (by constructor <;> decide) B h)
    · exact (cover13_iff_score B).mpr (scoreDirect (by constructor <;> decide) B h)
    · exact (cover14_iff_score B).mpr (scoreDirect (by constructor <;> decide) B h)
    · exact (cover15_iff_score B).mpr (score2 (by constructor <;> decide) B h)
    · exact (cover16_iff_score B).mpr (score2 (by constructor <;> decide) B h)

/-- Either of two actual literals suffices; no abstract clock slack remains. -/
theorem covers_iff_m10 (B : Nat) :
    Covers B ↔ Cover (WeightedBound B) (forgetHaltRows original10) :=
  (covers_iff_slow B).trans (cover10_iff_score B).symm

theorem covers_iff_m13 (B : Nat) :
    Covers B ↔ Cover (WeightedBound B) (forgetHaltRows original13) :=
  (covers_iff_slow B).trans (cover13_iff_score B).symm

/-- All-time weighted power avoidance is sufficient, for every bound. -/
theorem covers_of_powerAvoidance (B : Nat)
    (h : ∀ n j : Nat, Agent27.G16.weighted (Agent27.G16.sourceOrbit n)+6≠2^j) :
    Covers B :=
  allLeaves_of_allSafe B (G16CrossModels.allSafe_iff_weightedPowerAvoidance.mpr h)

/-- Only hits after the symbolic horizon need to be ruled out. -/
theorem champion_of_noLateHit
    (h : ∀ n, PrefixSafe n → ¬safe (specStep (sAt n)).2 → n≤2^(2^62)) :
    Covers (proposedTM63Moves+7) := by
  apply (covers_iff_slow _).mpr
  intro n hs hb
  exact first_hit_le_champion (c:=slow) (by constructor <;> decide) false n 0 hs
    (h n hs hb) (by decide)

/-- It suffices to exclude hits above the full champion's depth threshold. -/
theorem champion_of_noDeepHit
    (h : ∀ n, PrefixSafe n → ¬safe (specStep (sAt n)).2 →
      12*(sAt n).length+40≤2*G16ChampionCutoff.preLastRight 3 7 6 63) :
    Covers (proposedTM63Moves+7) := by
  apply (covers_iff_slow _).mpr
  intro n hs hb
  exact G16DepthChampion.first_hit_le_champion_of_depth (c:=slow)
    (by constructor <;> decide) false n 0 hs hb (by decide) (h n hs hb)

#print axioms champion_of_noDeepHit
#print axioms covers_iff_slow
#print axioms covers_iff_m10
#print axioms covers_iff_m13
#print axioms covers_of_powerAvoidance
#print axioms champion_of_noLateHit
end G16AllOriginal

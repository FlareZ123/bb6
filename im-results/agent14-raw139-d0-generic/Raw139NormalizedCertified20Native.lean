import Raw139NormalizedCertified20Finite
import Raw139NormalizedCertified19Native
import Raw139NormalizedPostTwelve48

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14Raw139NormalizedCertified20Native

set_option autoImplicit false

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedE0CutsFinite
open BB6.Agent14Raw139NormalizedE0OneRFFinite
open BB6.Agent14Raw139NormalizedE0TenAcceptedFinite
open BB6.Agent14Raw139NormalizedE0ElevenCertifiedFinite
open BB6.Agent14Raw139NormalizedCertified19Finite
open BB6.Agent14Raw139NormalizedCertified18Native
open BB6.Agent14Raw139NormalizedCertified19Native
open BB6.Agent14Raw139NormalizedCertified20Finite
open BB6.Agent14Raw139NormalizedE0TenNativeBounds

/-- All twenty exact normalized parent cylinders have Covers at the common
    cutoff 187,672,026.  The first nineteen are transported by the previously
    accepted native-bound theorem; the twentieth is supplied as a separate
    ZeroLF parent Cover premise at bound 19,007. -/
theorem native_twenty_to_B (B : Nat) (hb : 187672026 ≤ B)
    (hSix : ∀ q ∈ acceptedE0Six, Cover (WeightedBound 6766859) q)
    (hRF : Cover (WeightedBound 6024) e0OneRF)
    (hRA : Cover (WeightedBound 529714) e0OneRA)
    (hLB : Cover (WeightedBound 187672026) e0OneLB)
    (hLD : Cover (WeightedBound 29607414) e0OneLD)
    (hZeroRC : Cover (WeightedBound 1673363) e0ZeroRC)
    (hOneLC : Cover (WeightedBound 598)
      (leaf (4, ⟨true, false, 2⟩)))
    (hF1ZeroLD : Cover (WeightedBound 124)
      (leaf (5, ⟨false, false, 3⟩)))
    (hOneLF : Cover (WeightedBound 90794) BB6.Agent14Raw139NormalizedPostTwelve52.e0OneLF)
    (hC1ZeroLA : Cover (WeightedBound 266) BB6.Agent14Raw139NormalizedPostTwelve51.c1ZeroLA)
    (hC1ZeroLC : Cover (WeightedBound 321) BB6.Agent14Raw139NormalizedPostTwelve50.c1ZeroLC)
    (hOneLA : Cover (WeightedBound 881057) BB6.Agent14Raw139NormalizedPostTwelve49.e0OneLA)
    (hE0ZeroLC : Cover (WeightedBound 80377) BB6.Agent14Raw139NormalizedPostTwelve48.e0ZeroLC)
    (hC1ZeroRA : Cover (WeightedBound 14876970) BB6.Agent14Raw139NormalizedCertified19Finite.c1ZeroRA)
    (hZeroLF : Cover (WeightedBound 19007) e0ZeroLF) :
    ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q := by
  have hNineteen : ∀ q ∈ sourceAcceptedNineteen,
      Cover (WeightedBound B) q :=
    native_nineteen_to_B B hb hSix hRF hRA hLB hLD hZeroRC
      hOneLC hF1ZeroLD hOneLF hC1ZeroLA hC1ZeroLC hOneLA
      hE0ZeroLC hC1ZeroRA
  have hZeroLFAtB : Cover (WeightedBound B) e0ZeroLF :=
    mono_cover (Nat.le_trans (by decide : 19007 ≤ 187672026) hb) hZeroLF
  intro q hq
  simp only [sourceAcceptedTwenty, prospectiveTwenty, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact hZeroLFAtB
  · exact hNineteen q hq

/-- Conditional 20/47 Raw139 parent interface at the common
    champion-scale cutoff.  The remaining 43 sibling Covers, the rowRC/rowRE
    continuation implications, the terminal p7 Cover, and all 47 normalized
    residual Covers remain explicit premises; this is not a BB(6) upper bound. -/
theorem raw139_p0_from_47_native (B : Nat) (hb : 187672026 ≤ B)
    (hSix : ∀ q ∈ acceptedE0Six, Cover (WeightedBound 6766859) q)
    (hRF : Cover (WeightedBound 6024) e0OneRF)
    (hRA : Cover (WeightedBound 529714) e0OneRA)
    (hLB : Cover (WeightedBound 187672026) e0OneLB)
    (hLD : Cover (WeightedBound 29607414) e0OneLD)
    (hZeroRC : Cover (WeightedBound 1673363) e0ZeroRC)
    (hOneLC : Cover (WeightedBound 598)
      (leaf (4, ⟨true, false, 2⟩)))
    (hF1ZeroLD : Cover (WeightedBound 124)
      (leaf (5, ⟨false, false, 3⟩)))
    (hOneLF : Cover (WeightedBound 90794) BB6.Agent14Raw139NormalizedPostTwelve52.e0OneLF)
    (hC1ZeroLA : Cover (WeightedBound 266) BB6.Agent14Raw139NormalizedPostTwelve51.c1ZeroLA)
    (hC1ZeroLC : Cover (WeightedBound 321) BB6.Agent14Raw139NormalizedPostTwelve50.c1ZeroLC)
    (hOneLA : Cover (WeightedBound 881057) BB6.Agent14Raw139NormalizedPostTwelve49.e0OneLA)
    (hE0ZeroLC : Cover (WeightedBound 80377) BB6.Agent14Raw139NormalizedPostTwelve48.e0ZeroLC)
    (hC1ZeroRA : Cover (WeightedBound 14876970) BB6.Agent14Raw139NormalizedCertified19Finite.c1ZeroRA)
    (hZeroLF : Cover (WeightedBound 19007) e0ZeroLF)
    (ha : ∀ r ∈ acceptedRows,
      Cover (WeightedBound B) (child r.1 r.2))
    (h47 : ∀ p ∈ normalizedAfterSourceAcceptedTwenty,
      Cover (WeightedBound B) p)
    (hrc : Cover (WeightedBound B) (leaf rowRC) →
      Cover (WeightedBound B) (child rowRC.1 rowRC.2))
    (hre : Cover (WeightedBound B) (leaf rowRE) →
      Cover (WeightedBound B) (child rowRE.1 rowRE.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 :=
  raw139_cover B
    (Nat.le_trans (by decide : 59 ≤ 187672026) hb)
    ha
    (remainingTables_cover_from_47_certified B
      (native_twenty_to_B B hb hSix hRF hRA hLB hLD hZeroRC
        hOneLC hF1ZeroLD hOneLF hC1ZeroLA hC1ZeroLC hOneLA
        hE0ZeroLC hC1ZeroRA hZeroLF)
      h47)
    hrc hre hf

#print axioms native_twenty_to_B
#print axioms raw139_p0_from_47_native

end BB6.Agent14Raw139NormalizedCertified20Native

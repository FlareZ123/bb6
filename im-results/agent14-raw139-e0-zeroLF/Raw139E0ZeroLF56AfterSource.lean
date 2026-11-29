import Raw139NormalizedE0TenAcceptedConditional
import Raw139NormalizedCertified20Native
import Raw139NormalizedPostTwelve48
import E0ZeroLFDischarge

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14Raw139E0ZeroLF56AfterSource

set_option autoImplicit false

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedE0CutsFinite
open BB6.Agent14Raw139NormalizedE0TenAcceptedFinite
open BB6.Agent14Raw139NormalizedE0TenAcceptedConditional
open BB6.Agent14Raw139NormalizedCertified20Finite
open BB6.Agent14Raw139NormalizedCertified20Native
open BB6.Agent14Raw139NormalizedE0OneRFFinite
open BB6.Agent14Raw139NormalizedE0ElevenCertifiedFinite
open BB6.Agent14Raw139NormalizedCertified19Finite

/-- The source-certified six-hole ZeroLF parent coincides with exactly the
    same physical normalized E0 row, not with an informal code abbreviation. -/
theorem zeroLF_is_exact_normalized_E0 :
    e0ZeroLF = BB6.Agent14E0LFParent.parent := by
  exact BB6.Agent14Raw139Core.sameTable_sound (by decide)

/-- Transport a verified finite weighted Cover to a larger time cutoff. -/
theorem monotone_cover {A B : Nat} (hAB : A ≤ B) {p : PartialMachine}
    (h : Cover (WeightedBound A) p) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (h.sound m hm k d hk hd) hAB

/-- First unconditional original-source ZeroLF normalized E0 Cover, at any
    B >= 19007, after the exact 3862 source proof is joined to the parent. -/
theorem normalized_zeroLF_cover (B : Nat) (hb : 19007 ≤ B) :
    Cover (WeightedBound B) e0ZeroLF := by
  rw [zeroLF_is_exact_normalized_E0]
  exact monotone_cover hb BB6.Agent14E0LFParent.weighted

/-- The eleventh parent Cover is no longer a premise: the only E0 Cover
    assumptions are the *other ten* independently accepted families, plus
    the 56 normalized residuals. All 43 accepted siblings, rowRC/rowRE
    continuations and terminal p7 Cover remain explicit assumptions. -/
theorem raw139_p0_from_56_with_zeroLF_source (B : Nat)
    (hb : 19007 ≤ B)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hTen : ∀ q ∈ acceptedE0Ten, Cover (WeightedBound B) q)
    (h56 : ∀ p ∈ normalizedAfterEleven, Cover (WeightedBound B) p)
    (hrc : Cover (WeightedBound B) (leaf rowRC) →
      Cover (WeightedBound B) (child rowRC.1 rowRC.2))
    (hre : Cover (WeightedBound B) (leaf rowRE) →
      Cover (WeightedBound B) (child rowRE.1 rowRE.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 := by
  have hEleven : ∀ q ∈ acceptedE0Eleven,
      Cover (WeightedBound B) q := by
    intro q hq
    simp only [acceptedE0Eleven, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact normalized_zeroLF_cover B hb
    · exact hTen q hq
  exact raw139_p0_cover_from_56 B
    (Nat.le_trans (by decide : 59 ≤ 19007) hb)
    ha hEleven h56 hrc hre hf

#print axioms zeroLF_is_exact_normalized_E0
#print axioms monotone_cover
#print axioms normalized_zeroLF_cover
#print axioms raw139_p0_from_56_with_zeroLF_source

/-- The ZeroLF parent Cover at its native weighted cutoff. -/
theorem zeroLF_source_cover :
    Cover (WeightedBound 19007) e0ZeroLF :=
  normalized_zeroLF_cover 19007 (by decide : 19007 ≤ 19007)

/-- Source-accepted ZeroLF discharge instantiates the conditional 20/47
    Raw139 interface. The 43 sibling Covers, all 47 residual Covers, both
    continuation implications, and terminal p7 Cover remain explicit. -/
theorem raw139_p0_from_47_native_source (B : Nat)
    (hb : 187672026 ≤ B)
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
    (hC1ZeroRA : Cover (WeightedBound 14876970) c1ZeroRA)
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
  raw139_p0_from_47_native B hb hSix hRF hRA hLB hLD hZeroRC
    hOneLC hF1ZeroLD hOneLF hC1ZeroLA hC1ZeroLC hOneLA
    hE0ZeroLC hC1ZeroRA zeroLF_source_cover ha h47 hrc hre hf

#print axioms zeroLF_source_cover
#print axioms raw139_p0_from_47_native_source

end BB6.Agent14Raw139E0ZeroLF56AfterSource

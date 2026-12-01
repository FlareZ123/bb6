import G16AllRules
import G16OrbitBridge
import G16LiteralRoutes

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16WeightedLeaves
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath BB6.Agent19HardRoot G16CountedFamily G16OrbitBridge G16Bridge G16LiteralRoutes G16AllRules

def ScoreCondition (c : Clock) (fam : Bool) (D B : Nat) : Prop :=
  ∀ n, PrefixSafe n → ¬safe (specStep (sAt n)).2 → timeAt c fam (n+1)+1+D≤B

theorem score_of_safe (c : Clock) (fam : Bool) (D B : Nat) (h : AllSafe) :
    ScoreCondition c fam D B := by
  intro n _ hb
  exact False.elim (hb (h n))

theorem m01_source_eq : G16M01Rules.m01Original = original01 := rfl
theorem m01_halts_iff (k : Nat) :
    HaltsAfter original01 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock01 true (n+1) := by
  rw [← m01_source_eq]
  exact halts_iff_firstHit rules01_source (by decide) k
theorem cover01_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original01) ↔ ScoreCondition clock01 true 0 B := by
  rw [cover01_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m01_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m01_halts_iff k).mp hk
    exact h n hn hb
theorem cover01_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original01) :=
  (cover01_iff_score B).mpr (score_of_safe clock01 true 0 B h)
#print axioms m01_halts_iff
#print axioms cover01_iff_score
#print axioms cover01_allSafe

theorem m02_source_eq : G16M02Rules.m02Original = original02 := rfl
theorem m02_halts_iff (k : Nat) :
    HaltsAfter original02 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock02 true (n+1) := by
  rw [← m02_source_eq]
  exact halts_iff_firstHit rules02_source (by decide) k
theorem cover02_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original02) ↔ ScoreCondition clock02 true 0 B := by
  rw [cover02_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m02_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m02_halts_iff k).mp hk
    exact h n hn hb
theorem cover02_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original02) :=
  (cover02_iff_score B).mpr (score_of_safe clock02 true 0 B h)
#print axioms m02_halts_iff
#print axioms cover02_iff_score
#print axioms cover02_allSafe

theorem m03_source_eq : G16M03Rules.m03Original = original03 := rfl
theorem m03_halts_iff (k : Nat) :
    HaltsAfter original03 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock03 true (n+1) := by
  rw [← m03_source_eq]
  exact (reflect_halts_iff _ k).symm.trans (halts_iff_firstHit rules03_source (by decide) k)
theorem cover03_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original03) ↔ ScoreCondition clock03 true 1 B := by
  rw [cover03_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m03_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m03_halts_iff k).mp hk
    exact h n hn hb
theorem cover03_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original03) :=
  (cover03_iff_score B).mpr (score_of_safe clock03 true 1 B h)
#print axioms m03_halts_iff
#print axioms cover03_iff_score
#print axioms cover03_allSafe

theorem m04_source_eq : G16M04Rules.m04Original = original04 := rfl
theorem m04_halts_iff (k : Nat) :
    HaltsAfter original04 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock04 true (n+1) := by
  rw [← m04_source_eq]
  exact (reflect_halts_iff _ k).symm.trans (halts_iff_firstHit rules04_source (by decide) k)
theorem cover04_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original04) ↔ ScoreCondition clock04 true 1 B := by
  rw [cover04_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m04_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m04_halts_iff k).mp hk
    exact h n hn hb
theorem cover04_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original04) :=
  (cover04_iff_score B).mpr (score_of_safe clock04 true 1 B h)
#print axioms m04_halts_iff
#print axioms cover04_iff_score
#print axioms cover04_allSafe

theorem m05_source_eq : G16M05Rules.m05Original = original05 := rfl
theorem m05_halts_iff (k : Nat) :
    HaltsAfter original05 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock05 true (n+1) := by
  rw [← m05_source_eq]
  exact (reflect_halts_iff _ k).symm.trans (halts_iff_firstHit rules05_source (by decide) k)
theorem cover05_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original05) ↔ ScoreCondition clock05 true 0 B := by
  rw [cover05_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m05_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m05_halts_iff k).mp hk
    exact h n hn hb
theorem cover05_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original05) :=
  (cover05_iff_score B).mpr (score_of_safe clock05 true 0 B h)
#print axioms m05_halts_iff
#print axioms cover05_iff_score
#print axioms cover05_allSafe

theorem m06_source_eq : G16M06Rules.m06Original = original06 := rfl
theorem m06_halts_iff (k : Nat) :
    HaltsAfter original06 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock06 true (n+1) := by
  rw [← m06_source_eq]
  exact halts_iff_firstHit rules06_source (by decide) k
theorem cover06_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original06) ↔ ScoreCondition clock06 true 0 B := by
  rw [cover06_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m06_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m06_halts_iff k).mp hk
    exact h n hn hb
theorem cover06_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original06) :=
  (cover06_iff_score B).mpr (score_of_safe clock06 true 0 B h)
#print axioms m06_halts_iff
#print axioms cover06_iff_score
#print axioms cover06_allSafe

theorem m07_source_eq : G16M07Rules.m07Original = original07 := rfl
theorem m07_halts_iff (k : Nat) :
    HaltsAfter original07 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock07 true (n+1) := by
  rw [← m07_source_eq]
  exact halts_iff_firstHit rules07_source (by decide) k
theorem cover07_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original07) ↔ ScoreCondition clock07 true 0 B := by
  rw [cover07_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m07_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m07_halts_iff k).mp hk
    exact h n hn hb
theorem cover07_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original07) :=
  (cover07_iff_score B).mpr (score_of_safe clock07 true 0 B h)
#print axioms m07_halts_iff
#print axioms cover07_iff_score
#print axioms cover07_allSafe

theorem m08_source_eq : G16M08Rules.m08Original = original08 := rfl
theorem m08_halts_iff (k : Nat) :
    HaltsAfter original08 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock08 false (n+1) := by
  rw [← m08_source_eq]
  exact halts_iff_firstHit rules08_source (by decide) k
theorem cover08_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original08) ↔ ScoreCondition clock08 false 0 B := by
  rw [cover08_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m08_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m08_halts_iff k).mp hk
    exact h n hn hb
theorem cover08_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original08) :=
  (cover08_iff_score B).mpr (score_of_safe clock08 false 0 B h)
#print axioms m08_halts_iff
#print axioms cover08_iff_score
#print axioms cover08_allSafe

theorem m09_source_eq : G16M09Rules.m09Original = original09 := rfl
theorem m09_halts_iff (k : Nat) :
    HaltsAfter original09 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock09 true (n+1) := by
  rw [← m09_source_eq]
  exact halts_iff_firstHit rules09_source (by decide) k
theorem cover09_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original09) ↔ ScoreCondition clock09 true 0 B := by
  rw [cover09_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m09_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m09_halts_iff k).mp hk
    exact h n hn hb
theorem cover09_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original09) :=
  (cover09_iff_score B).mpr (score_of_safe clock09 true 0 B h)
#print axioms m09_halts_iff
#print axioms cover09_iff_score
#print axioms cover09_allSafe

theorem m10_source_eq : G16M10Rules.m10Original = original10 := rfl
theorem m10_halts_iff (k : Nat) :
    HaltsAfter original10 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock10 false (n+1) := by
  rw [← m10_source_eq]
  exact halts_iff_firstHit rules10_source (by decide) k
theorem cover10_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original10) ↔ ScoreCondition clock10 false 0 B := by
  rw [cover10_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m10_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m10_halts_iff k).mp hk
    exact h n hn hb
theorem cover10_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original10) :=
  (cover10_iff_score B).mpr (score_of_safe clock10 false 0 B h)
#print axioms m10_halts_iff
#print axioms cover10_iff_score
#print axioms cover10_allSafe

theorem m11_source_eq : G16M11Rules.m11Original = original11 := rfl
theorem m11_halts_iff (k : Nat) :
    HaltsAfter original11 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock11 true (n+1) := by
  rw [← m11_source_eq]
  exact halts_iff_firstHit rules11_source (by decide) k
theorem cover11_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original11) ↔ ScoreCondition clock11 true 0 B := by
  rw [cover11_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m11_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m11_halts_iff k).mp hk
    exact h n hn hb
theorem cover11_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original11) :=
  (cover11_iff_score B).mpr (score_of_safe clock11 true 0 B h)
#print axioms m11_halts_iff
#print axioms cover11_iff_score
#print axioms cover11_allSafe

theorem m12_source_eq : G16M12Rules.m12Original = original12 := rfl
theorem m12_halts_iff (k : Nat) :
    HaltsAfter original12 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock12 false (n+1) := by
  rw [← m12_source_eq]
  exact halts_iff_firstHit rules12_source (by decide) k
theorem cover12_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original12) ↔ ScoreCondition clock12 false 0 B := by
  rw [cover12_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m12_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m12_halts_iff k).mp hk
    exact h n hn hb
theorem cover12_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original12) :=
  (cover12_iff_score B).mpr (score_of_safe clock12 false 0 B h)
#print axioms m12_halts_iff
#print axioms cover12_iff_score
#print axioms cover12_allSafe

theorem m13_source_eq : G16M13Rules.m13Original = original13 := rfl
theorem m13_halts_iff (k : Nat) :
    HaltsAfter original13 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock13 false (n+1) := by
  rw [← m13_source_eq]
  exact halts_iff_firstHit rules13_source (by decide) k
theorem cover13_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original13) ↔ ScoreCondition clock13 false 0 B := by
  rw [cover13_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m13_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m13_halts_iff k).mp hk
    exact h n hn hb
theorem cover13_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original13) :=
  (cover13_iff_score B).mpr (score_of_safe clock13 false 0 B h)
#print axioms m13_halts_iff
#print axioms cover13_iff_score
#print axioms cover13_allSafe

theorem m14_source_eq : G16M14Rules.m14Original = original14 := rfl
theorem m14_halts_iff (k : Nat) :
    HaltsAfter original14 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock14 false (n+1) := by
  rw [← m14_source_eq]
  exact (reflect_halts_iff _ k).symm.trans (halts_iff_firstHit rules14_source (by decide) k)
theorem cover14_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original14) ↔ ScoreCondition clock14 false 0 B := by
  rw [cover14_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m14_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m14_halts_iff k).mp hk
    exact h n hn hb
theorem cover14_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original14) :=
  (cover14_iff_score B).mpr (score_of_safe clock14 false 0 B h)
#print axioms m14_halts_iff
#print axioms cover14_iff_score
#print axioms cover14_allSafe

theorem m15_source_eq : G16M15Rules.m15Original = original15 := rfl
theorem m15_halts_iff (k : Nat) :
    HaltsAfter original15 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock15 false (n+1) := by
  rw [← m15_source_eq]
  exact halts_iff_firstHit rules15_source (by decide) k
theorem cover15_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original15) ↔ ScoreCondition clock15 false 0 B := by
  rw [cover15_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m15_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m15_halts_iff k).mp hk
    exact h n hn hb
theorem cover15_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original15) :=
  (cover15_iff_score B).mpr (score_of_safe clock15 false 0 B h)
#print axioms m15_halts_iff
#print axioms cover15_iff_score
#print axioms cover15_allSafe

theorem m16_source_eq : G16M16Rules.m16Original = original16 := rfl
theorem m16_halts_iff (k : Nat) :
    HaltsAfter original16 k ↔ ∃ n, PrefixSafe n ∧ ¬safe (specStep (sAt n)).2 ∧
      k=timeAt clock16 false (n+1) := by
  rw [← m16_source_eq]
  exact halts_iff_firstHit rules16_source (by decide) k
theorem cover16_iff_score (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original16) ↔ ScoreCondition clock16 false 0 B := by
  rw [cover16_iff]
  constructor
  · intro h n hn hb
    exact h _ ((m16_halts_iff _).mpr ⟨n,hn,hb,rfl⟩)
  · intro h k hk
    obtain ⟨n,hn,hb,rfl⟩ := (m16_halts_iff k).mp hk
    exact h n hn hb
theorem cover16_allSafe (B : Nat) (h : AllSafe) :
    Cover (WeightedBound B) (forgetHaltRows original16) :=
  (cover16_iff_score B).mpr (score_of_safe clock16 false 0 B h)
#print axioms m16_halts_iff
#print axioms cover16_iff_score
#print axioms cover16_allSafe

def leaves : List PartialMachine :=
  [forgetHaltRows original01,
   forgetHaltRows original02,
   forgetHaltRows original03,
   forgetHaltRows original04,
   forgetHaltRows original05,
   forgetHaltRows original06,
   forgetHaltRows original07,
   forgetHaltRows original08,
   forgetHaltRows original09,
   forgetHaltRows original10,
   forgetHaltRows original11,
   forgetHaltRows original12,
   forgetHaltRows original13,
   forgetHaltRows original14,
   forgetHaltRows original15,
   forgetHaltRows original16]

theorem allLeaves_of_allSafe (B : Nat) (h : AllSafe) :
    ∀ p ∈ leaves, Cover (WeightedBound B) p := by
  intro p hp
  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover01_allSafe B h
  · exact cover02_allSafe B h
  · exact cover03_allSafe B h
  · exact cover04_allSafe B h
  · exact cover05_allSafe B h
  · exact cover06_allSafe B h
  · exact cover07_allSafe B h
  · exact cover08_allSafe B h
  · exact cover09_allSafe B h
  · exact cover10_allSafe B h
  · exact cover11_allSafe B h
  · exact cover12_allSafe B h
  · exact cover13_allSafe B h
  · exact cover14_allSafe B h
  · exact cover15_allSafe B h
  · exact cover16_allSafe B h

#print axioms allLeaves_of_allSafe
end G16WeightedLeaves

import HardRootCore
import Raw133Base

/-!
H272 / #429 exact-count ingestion, not an independent halting proof.

The Rocq theorem bb6_holdout_steps is external. Its translation into
HaltsAfter h272 ordinaryCount is an EXPLICIT premise throughout.
No axiom is introduced and no Cover is claimed without this premise.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent30H272
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6.Agent8TNFPath BB6.Agent19HardRoot

def h272 : Machine := literal
  [some ⟨true,true,1⟩, some ⟨false,false,5⟩,
   some ⟨true,true,2⟩, some ⟨true,true,0⟩,
   some ⟨false,true,3⟩, some ⟨false,true,1⟩,
   some ⟨true,false,4⟩, none,
   some ⟨false,false,0⟩, some ⟨true,false,4⟩,
   some ⟨true,true,3⟩, some ⟨true,false,0⟩]

def ordinaryCount : Nat :=
  6448902863343978619509980365051027907909194602118636181048891434378153619188133

def schedule : List (Nat × Slot) :=
  [(1,(1,false)), (2,(2,false)), (3,(3,false)), (4,(4,false)),
   (5,(0,true)), (6,(5,true)), (8,(1,true)), (11,(2,true)),
   (17,(5,false)), (19,(4,true))]

theorem h272_path : FirstHolePath (forgetHaltRows h272) 6 :=
  checked_from_root _ schedule (by decide +kernel)

theorem h272_parent : compatible BB6.Agent1Raw133.parent h272 :=
  (parentCheck_iff _ _).mp (by decide +kernel)

theorem h272_child : compatible (BB6.Agent1Raw133.child ⟨false,false,0⟩) h272 :=
  (parentCheck_iff _ _).mp (by decide +kernel)

theorem h272_leaf_child : ∀ m, compatible (forgetHaltRows h272) m →
    compatible (BB6.Agent1Raw133.child ⟨false,false,0⟩) m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) h272_child

theorem h272_cover_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows h272) ↔
      ∀ k, HaltsAfter h272 k → k+1+1 ≤ B :=
  cover_iff_of_checks h272 (3,true) [0,1] 1 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)

theorem h272_exact_threshold (h : HaltsAfter h272 ordinaryCount) (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows h272) ↔ ordinaryCount+2 ≤ B := by
  rw [h272_cover_iff]
  constructor
  · intro hh
    have hb := hh ordinaryCount h
    omega
  · intro hb k hk
    have he := halting_time_unique h272 k ordinaryCount hk h
    omega

theorem h272_count_bound : ordinaryCount + 2 ≤ 2^262 := by decide +kernel

theorem h272_cover_at_large_threshold (h : HaltsAfter h272 ordinaryCount)
    (B : Nat) (hb : 2^262 ≤ B) :
    Cover (WeightedBound B) (forgetHaltRows h272) :=
  (h272_exact_threshold h B).mpr (Nat.le_trans h272_count_bound hb)

/-- The unique undefined row is the actual D1 query at the count supplied
    by the external exact theorem. No finite trace is substituted for it. -/
theorem h272_final_query (h : HaltsAfter h272 ordinaryCount) :
    ∃ c, run h272 ordinaryCount blank = some c ∧ readSlot c = (3,true) := by
  have ⟨hh,ho⟩ := oneHaltCheck_sound h272 (3,true) (by decide +kernel)
  cases hr : run h272 ordinaryCount blank with
  | none =>
    have hs := h.1
    change (run h272 ordinaryCount blank).isSome = true at hs
    rw [hr] at hs
    exact False.elim (Bool.noConfusion hs)
  | some c =>
    refine ⟨c,rfl,?_⟩
    by_cases he : readSlot c = (3,true)
    · exact he
    · obtain ⟨mv,hm⟩ := ho (readSlot c) he
      have hd := h.2
      change run h272 (ordinaryCount+1) blank = none at hd
      rw [run,hr] at hd
      simp [rawStep,hm] at hd

/-- The surcharge is realizable by a six-state blank-root machine, not
    merely a worst-case arithmetic overestimate. -/
theorem h272_weighted_attainment (h : HaltsAfter h272 ordinaryCount) :
    Attainable (ordinaryCount+2) := by
  obtain ⟨m,hm⟩ := weighted_first_one_realized h272 1 ordinaryCount
    (by decide +kernel) h (by decide +kernel)
  exact ⟨m,1+ordinaryCount,hm,by omega⟩

/-- Ready for the original Raw133 Cut consumer; all 25 completions are
    covered, conditional only on the exact blank-source halting theorem. -/
def h272_cut (h : HaltsAfter h272 ordinaryCount) : BB6.Agent46CanonicalCut.Cut :=
  .bounded (forgetHaltRows h272) (ordinaryCount+2)
    ((h272_exact_threshold h _).mpr (Nat.le_refl _)).sound

theorem h272_cut_check (h : HaltsAfter h272 ordinaryCount) (B : Nat)
    (hb : ordinaryCount+2 ≤ B) :
    BB6.Agent46CanonicalCut.check B (forgetHaltRows h272) 6 (h272_cut h) = true := by
  have ht : BB6.Agent31ThreeHole.tableOK (forgetHaltRows h272) (forgetHaltRows h272) = true := by decide +kernel
  simp [h272_cut, BB6.Agent46CanonicalCut.check, ht, hb]

#print axioms h272_path
#print axioms h272_parent
#print axioms h272_child
#print axioms h272_leaf_child
#print axioms h272_cover_iff
#print axioms h272_exact_threshold
#print axioms h272_count_bound
#print axioms h272_cover_at_large_threshold
#print axioms h272_final_query
#print axioms h272_weighted_attainment
#print axioms h272_cut
#print axioms h272_cut_check
end BB6.Agent30H272

import Raw140RootCut
import Raw140ThreeHoleCut
import Raw40FamilyFilterBase

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
The accepted three-hole cut is not a global Raw140 table. Compose it with
the actual nine-hole root roster by literal inclusion. Retain every sibling
outside that cylinder, and propagate the existing TNF renaming witness.
-/
namespace BB6.Agent15Raw140RootSubparent

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot BB6.Agent19Raw40.FamilyFilter

abbrev root9 : PartialMachine := BB6.Agent10Raw140.parent
abbrev sub3 : PartialMachine := BB6.Agent10Raw140ThreeHole.parent
abbrev Roster := List (List Move × PartialMachine)
abbrev oldRoster : Roster := BB6.Agent10Raw140.before

def selected (xs : Roster) : Roster :=
  xs.filter fun e => tableExtends sub3 e.2

def outside (xs : Roster) : Roster :=
  xs.filter fun e => !tableExtends sub3 e.2

def graft (xs : Roster) : Roster :=
  outside xs ++ BB6.Agent10Raw140ThreeHole.remaining

def refined : Roster := graft oldRoster

theorem selected_count : (selected oldRoster).length = 47 := by decide +kernel

theorem outside_count : (outside oldRoster).length = 767 := by decide +kernel

/-- Every new child is inside an old selected cylinder; no unrelated
    obligation is introduced by this local replacement. -/
theorem new_children_contained :
    BB6.Agent10Raw140ThreeHole.remaining.all
      (fun f => (selected oldRoster).any (fun e => tableExtends e.2 f.2)) = true := by
  decide +kernel

theorem refined_count : refined.length = 779 := by
  change ((outside oldRoster) ++ BB6.Agent10Raw140ThreeHole.remaining).length = 779
  rw [List.length_append, outside_count, BB6.Agent10Raw140ThreeHole.remaining_count]

/-- Applicable also to stronger upstream cuts, without assuming that
    the three-hole subparent occurs as an exact roster member. -/
theorem graft_sound {B : Nat} (hB : 10010 ≤ B) {xs : Roster} {m : Machine}
    (h : WeightedBound B m ∨ ∃ e ∈ xs, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ graft xs, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hi : tableExtends sub3 e.2 = true
    · rcases BB6.Agent10Raw140ThreeHole.quotient_sound m
        (extends_quotient hi hq) with hb | ⟨f,hf,hfq⟩
      · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) hB)
      · exact Or.inr ⟨f,List.mem_append.mpr (Or.inr hf),hfq⟩
    · have hf : e ∈ outside xs := by simp [outside,he,hi]
      exact Or.inr ⟨e,List.mem_append.mpr (Or.inl hf),hq⟩

theorem refined_sound (m : Machine) (hm : TNFQuotientCompatible root9 m) :
    WeightedBound 10010 m ∨ ∃ e ∈ refined, TNFQuotientCompatible e.2 m := by
  apply graft_sound (by decide)
  rcases BB6.Agent10Raw140.root_sound m hm with hb | hr
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · exact Or.inr hr

theorem refined_root_entries :
    refined.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  decide +kernel

theorem refined_cover_at {B : Nat} (hB : 10010 ≤ B)
    (hrest : ∀ e ∈ refined, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) root9 := by
  apply Cover.leaf
  intro m hm
  rcases refined_sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp refined_root_entries e he)
    exact quotientSafe hf (hrest e he).sound m hq

#print axioms selected_count
#print axioms outside_count
#print axioms new_children_contained
#print axioms refined_count
#print axioms graft_sound
#print axioms refined_sound
#print axioms refined_root_entries
#print axioms refined_cover_at

end BB6.Agent15Raw140RootSubparent

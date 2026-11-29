import Raw140RootSubparent
import Raw140RootPlus
import Raw140SourceGraft

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Three-way composition for the authentic nine-hole Raw140 root.

Start from the plus 661-leaf root cut. On each remaining leaf, replace it
when it extends the actual three-hole subparent; discharge exact source
leaves independently. This is not an arithmetic sum of reductions: every
filter is checked against the literal partial tables, and quotient transport
is preserved. The selected candidate is used only when it is strictly smaller
than the plus frontier; otherwise the proof falls back to the plus frontier.
-/
namespace BB6.Agent15Raw140RootPlusCombined

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent19Raw40.FamilyFilter
open BB6.Agent10Nov26 BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster

abbrev root9 : PartialMachine := BB6.Agent10Raw140.parent
abbrev sub3 : PartialMachine := BB6.Agent10Raw140ThreeHole.parent
abbrev Roster := List (List Move × PartialMachine)

def outsideAfterPlus : Roster :=
  BB6.Agent10Raw140.afterPlus.filter fun e =>
    !(tableExtends sub3 e.2) && !(BB6.Agent10Raw140.matchesSource e.2)

def candidate : Roster :=
  outsideAfterPlus ++ BB6.Agent10Raw140ThreeHole.remaining

/-- Choose the three-way graft only when it strictly beats the 661-leaf
    plus cut; otherwise preserve the existing plus frontier unchanged. -/
def refined : Roster :=
  if candidate.length < 661 then candidate else BB6.Agent10Raw140.afterPlus

theorem candidate_sound (m : Machine)
    (hm : TNFQuotientCompatible root9 m) :
    WeightedBound 10010 m ∨
      ∃ e ∈ candidate, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent10Raw140.plus_sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · by_cases hi : tableExtends sub3 e.2 = true
    · rcases BB6.Agent10Raw140ThreeHole.quotient_sound m
        (extends_quotient hi hq) with hb | ⟨f,hf,hfq⟩
      · exact Or.inl hb
      · exact Or.inr ⟨f,List.mem_append.mpr (Or.inr hf),hfq⟩
    · by_cases hs : BB6.Agent10Raw140.matchesSource e.2 = true
      · obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp hs
        have heq := sameTable_sound ht
        have he' : e ∈ BB6.Agent10Raw140.before :=
          (List.mem_filter.mp he).1
        have hf := of_decide_eq_true
          (List.all_eq_true.mp BB6.Agent10Raw140.plus_root_entries e he')
        have hc : Cover (WeightedBound 10010) p :=
          BB6.Agent10Raw140.source_safe hp
        rw [← heq] at hc
        exact Or.inl (quotientSafe hf hc.sound m hq)
      · have he' : e ∈ outsideAfterPlus := by
          simp [outsideAfterPlus, he, hi, hs]
        exact Or.inr ⟨e,List.mem_append.mpr (Or.inl he'),hq⟩

theorem afterPlus_root_entries :
    BB6.Agent10Raw140.afterPlus.all
      (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he' : e ∈ BB6.Agent10Raw140.before := (List.mem_filter.mp he).1
  exact List.all_eq_true.mp BB6.Agent10Raw140.plus_root_entries e he'

theorem candidate_root_entries :
    candidate.all
      (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  apply List.all_eq_true.mpr
  intro e he
  rcases List.mem_append.mp he with h | h
  · have he' : e ∈ BB6.Agent10Raw140.afterPlus :=
      (List.mem_filter.mp h).1
    exact List.all_eq_true.mp afterPlus_root_entries e he'
  · have he' : e ∈ BB6.Agent15Raw140RootSubparent.refined :=
      List.mem_append.mpr (Or.inr h)
    exact List.all_eq_true.mp
      BB6.Agent15Raw140RootSubparent.refined_root_entries e he'

theorem refined_count_le_661 : refined.length ≤ 661 := by
  by_cases h : candidate.length < 661
  · simpa [refined,h] using Nat.le_of_lt h
  · simp [refined,h,BB6.Agent10Raw140.afterPlus_count]

theorem refined_root_entries :
    refined.all
      (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  by_cases h : candidate.length < 661
  · simpa [refined,h] using candidate_root_entries
  · simpa [refined,h] using afterPlus_root_entries

theorem refined_sound (m : Machine)
    (hm : TNFQuotientCompatible root9 m) :
    WeightedBound 10010 m ∨
      ∃ e ∈ refined, TNFQuotientCompatible e.2 m := by
  by_cases h : candidate.length < 661
  · simpa [refined,h] using candidate_sound m hm
  · rcases BB6.Agent10Raw140.plus_sound m hm with hb | hr
    · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr (by simpa [refined,h] using hr)

theorem refined_cover_at {B : Nat} (hB : 10010 ≤ B)
    (hrest : ∀ e ∈ refined, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) root9 := by
  apply Cover.leaf
  intro m hm
  rcases refined_sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp refined_root_entries e he)
    exact quotientSafe hf (hrest e he).sound m hq

#eval candidate.length
#eval refined.length
#print axioms candidate_sound
#print axioms refined_count_le_661
#print axioms refined_root_entries
#print axioms refined_sound
#print axioms refined_cover_at

end BB6.Agent15Raw140RootPlusCombined

import Raw55Union172
import Raw55RE1BatchA
import Raw55RE1BatchB
import Raw55RE1BatchC
import Raw55RE1BatchD
import Raw55OLF1RAFinal
import Raw55OLFBatchRest

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Union173
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55RE1BatchA.selected p ||
  BB6.Agent9Raw55RE1BatchB.selected p ||
  BB6.Agent9Raw55RE1BatchC.selected p ||
  BB6.Agent9Raw55RE1BatchD.selected p ||
  BB6.Agent9Raw55OLF1RAFinal.selected p ||
  BB6.Agent9Raw55OLFBatchRest.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact BB6.Agent9Raw55RE1BatchA.selected_sound p h m hm
  · exact BB6.Agent9Raw55RE1BatchB.selected_sound p h m hm
  · exact BB6.Agent9Raw55RE1BatchC.selected_sound p h m hm
  · exact BB6.Agent9Raw55RE1BatchD.selected_sound p h m hm
  · exact BB6.Agent9Raw55OLF1RAFinal.selected_sound p h m hm
  · exact BB6.Agent9Raw55OLFBatchRest.selected_sound p h m hm

def removed := BB6.Agent9Raw55Union172.remaining.filter (fun e => selected e.2)
def remaining := BB6.Agent9Raw55Union172.remaining.filter (fun e => !selected e.2)

theorem partition_count_join : removed.length + remaining.length = 95 := by decide
theorem selected_exhausted_join :
    remaining.all (fun e => !selected e.2) = true := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union172.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hs : selected e.2 with
    | true =>
      have hb := selected_sound e.2 hs m hq
      exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))
    | false =>
      exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hs]⟩,hq⟩

#eval removed.length
#eval remaining.length
-- The exact counts are evaluated in the source gate; do not assume disjointness.
#print axioms selected_sound
#print axioms partition_count_join
#print axioms selected_exhausted_join
#print axioms refined_join
end BB6.Agent9Raw55Union173

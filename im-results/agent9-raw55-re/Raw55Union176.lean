import Raw55Union175
import Raw55OLFBatch1LEFinal
import Raw55LB1BatchC

set_option maxRecDepth 550000
set_option maxHeartbeats 0

/-! Consume the final OLF child and the new LB1 batch together. The
434 first-query witness requires the high bound, even though the old
union and the LB1 batch can use much smaller bounds. -/
namespace BB6.Agent25Raw55Union176
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55OLFBatch1LEFinal.selected p ||
  BB6.Agent9Raw55LB1BatchC.selected p

def removed := BB6.Agent9Raw55Union175.remaining.filter (fun e => selected e.2)
def remaining := BB6.Agent9Raw55Union175.remaining.filter (fun e => !selected e.2)

theorem removed_count : removed.length = 5 := by decide
theorem remaining_count : remaining.length = 74 := by decide

theorem selected_sound_join (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 84192029983184729 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with h | h
  · exact BB6.Agent9Raw55OLFBatch1LEFinal.selected_sound p h m hm
  · have hb := BB6.Agent9Raw55LB1BatchC.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 84192029983184729 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union175.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hs : selected e.2 with
    | true => exact Or.inl (selected_sound_join e.2 hs m hq)
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hs]⟩,hq⟩

/-- Independently transcribed residual selector. Whole surviving E1
groups are 0LB, 0LE, 1LE, 1RA and 1RF. Only six C1 children survive
under E1=1LB. The source gate checks their exact canonical addresses. -/
def expected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55Union169.oneOf p (4,true)
    [⟨false,false,1⟩,⟨false,false,4⟩,⟨true,false,4⟩,
     ⟨true,true,0⟩,⟨true,true,5⟩] ||
  (BB6.Agent9Raw55Union169.oneOf p (4,true) [⟨true,false,1⟩] &&
    BB6.Agent9Raw55Union169.oneOf p (2,true)
      [⟨true,false,4⟩,⟨true,false,5⟩,⟨true,true,0⟩,
       ⟨true,true,1⟩,⟨true,true,4⟩,⟨true,true,5⟩])

theorem roster_addresses :
    remaining.map Prod.fst =
      (BB6.Agent25Raw55Progress.remaining.filter (fun e => expected e.2)).map Prod.fst := by
  decide

theorem olf_exhausted :
    remaining.all (fun e => !BB6.Agent9Raw55Union169.oneOf e.2 (4,true)
      [⟨false,false,5⟩]) = true := by decide

theorem residual_roots :
    remaining.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  decide

/-- Direct future parent closure, with no global roster graft or extra
low-bound assumption. All remaining Covers must still be supplied. -/
theorem cover_of_remaining {B : Nat} (hB : 84192029983184729 ≤ B)
    (h : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) BB6.Agent25Raw55Cut.parent := by
  refine Cover.leaf _ ?_
  intro m hm
  rcases refined_join m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp residual_roots e he)
    exact quotientSafe hf (h e he).sound m hq

#eval removed.length
#eval remaining.length
#print axioms removed_count
#print axioms remaining_count
#print axioms selected_sound_join
#print axioms refined_join
#print axioms roster_addresses
#print axioms olf_exhausted
#print axioms residual_roots
#print axioms cover_of_remaining
end BB6.Agent25Raw55Union176

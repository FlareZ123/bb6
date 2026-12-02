import Raw55WholeSibling93
import Raw55Accepted54
import Raw55LB1BatchA
import Raw55LB1BatchB
import Raw55ZeroRCFull
import Raw55OLFBatchNew

set_option maxRecDepth 550000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55Union169
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

/-- All six independent, exact original-source selectors are combined on the
same post-sweep roster. In particular no count is subtracted twice. -/
def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55WholeSibling93.selected p ||
  BB6.Agent9Raw55Accepted54.selected p ||
  BB6.Agent9Raw55LB1BatchA.selected p ||
  BB6.Agent9Raw55LB1BatchB.selected p ||
  BB6.Agent9Raw55ZeroRCFull.selected p ||
  BB6.Agent9Raw55OLFBatchNew.selected p

theorem selected_sound_join (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 100006 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · have hb := BB6.Agent9Raw55WholeSibling93.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55Accepted54.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LB1BatchA.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LB1BatchB.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55ZeroRCFull.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55OLFBatchNew.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

/-- Independently transcribed receiving-roster selector; only the indicated
E1, C1 and F0 values are used. The base is the exact post-sweep roster. -/
def oneOf (p : PartialMachine) (s : Slot) (xs : List Move) : Bool :=
  xs.any fun x => decide (p s = some (some x))

def expectedSelected (p : PartialMachine) : Bool :=
  oneOf p (4,true) [⟨false,true,0⟩, ⟨false,true,1⟩, ⟨false,true,4⟩, ⟨false,true,5⟩, ⟨true,false,2⟩, ⟨true,true,3⟩, ⟨false,false,0⟩, ⟨true,true,1⟩, ⟨true,true,2⟩, ⟨true,false,0⟩, ⟨true,false,5⟩] ||
  (oneOf p (4,true) [⟨false,false,5⟩] &&
    oneOf p (5,false) [⟨false,true,0⟩, ⟨false,true,1⟩, ⟨false,true,2⟩, ⟨false,true,4⟩, ⟨false,true,5⟩, ⟨true,true,2⟩, ⟨false,false,3⟩, ⟨true,true,5⟩, ⟨true,true,1⟩, ⟨false,false,5⟩, ⟨false,false,2⟩, ⟨true,true,4⟩, ⟨false,false,1⟩, ⟨true,false,2⟩]) ||
  (oneOf p (4,true) [⟨true,false,1⟩] &&
    oneOf p (2,true) [⟨false,true,3⟩, ⟨true,true,3⟩, ⟨false,false,3⟩, ⟨false,false,0⟩, ⟨false,false,1⟩, ⟨false,true,0⟩, ⟨false,true,1⟩, ⟨false,true,4⟩, ⟨false,true,5⟩]) ||
  (oneOf p (4,true) [⟨false,true,2⟩] &&
    oneOf p (2,true) [⟨false,false,4⟩, ⟨false,false,5⟩, ⟨false,true,4⟩, ⟨false,true,5⟩, ⟨true,false,0⟩, ⟨true,false,1⟩, ⟨true,false,2⟩, ⟨true,false,4⟩, ⟨true,true,3⟩, ⟨true,true,4⟩, ⟨true,true,5⟩])

theorem selected_agrees_join :
    BB6.Agent25Raw55Progress.remaining.all
      (fun e => selected e.2 == expectedSelected e.2) = true := by decide

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count_join :
    (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 169 := by decide
theorem remaining_count_join : remaining.length = 102 := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound_join e.2 hh m hq)

#print axioms selected_sound_join
#print axioms selected_agrees_join
#print axioms removed_count_join
#print axioms remaining_count_join
#print axioms refined_join
end BB6.Agent9Raw55Union169

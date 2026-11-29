import CanonicalPrefixFast
import Raw36Cut

namespace BB6.Agent28D116
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent29Raw36
open BB6.Agent47PartialAudit BB6.Agent47CanonicalFrontier BB6.Agent19CanonicalPartial
abbrev p : PartialMachine := refine BB6.Agent29Raw36.parent (3,true) (some ⟨true,false,4⟩)
abbrev kid (mv : Move) : PartialMachine := refine p (4,true) (some mv)
theorem root : p initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem nohalt : weightedTNFNoAssignedHalt p := weightedTNFNoAssignedHalt_refine _ _ _ parent_nohalt
theorem support : TNFSupport p 5 := supportOK_sound _ _ (by decide)
theorem kid_root (mv : Move) : kid mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne p (4,true) (some mv) (by decide) root
theorem kid_nohalt (mv : Move) : weightedTNFNoAssignedHalt (kid mv) :=
  weightedTNFNoAssignedHalt_refine _ _ _ nohalt
theorem kid02_bound : ∀ m, compatible (kid ⟨false,false,2⟩) m → WeightedBound 12 m :=
  BB6.Agent29CanonicalFast.bound 12 (kid ⟨false,false,2⟩) 5 (.cycle 8 1 false 0) (by decide) (supportOK_sound _ _ (by decide)) (kid_root _) (kid_nohalt _) (by decide)
theorem kid02_cover : Cover (WeightedBound 12) (kid ⟨false,false,2⟩) := Cover.leaf _ kid02_bound
theorem kid03_bound : ∀ m, compatible (kid ⟨false,false,3⟩) m → WeightedBound 12 m :=
  BB6.Agent29CanonicalFast.bound 12 (kid ⟨false,false,3⟩) 5 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (kid_root _) (kid_nohalt _) (by decide)
theorem kid03_cover : Cover (WeightedBound 12) (kid ⟨false,false,3⟩) := Cover.leaf _ kid03_bound
theorem kid15_bound : ∀ m, compatible (kid ⟨true,false,3⟩) m → WeightedBound 12 m :=
  BB6.Agent29CanonicalFast.bound 12 (kid ⟨true,false,3⟩) 5 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (kid_root _) (kid_nohalt _) (by decide)
theorem kid15_cover : Cover (WeightedBound 12) (kid ⟨true,false,3⟩) := Cover.leaf _ kid15_bound
theorem kid21_bound : ∀ m, compatible (kid ⟨true,true,3⟩) m → WeightedBound 12 m :=
  BB6.Agent29CanonicalFast.bound 12 (kid ⟨true,true,3⟩) 5 (.cycle 5 2 true 0) (by decide) (supportOK_sound _ _ (by decide)) (kid_root _) (kid_nohalt _) (by decide)
theorem kid21_cover : Cover (WeightedBound 12) (kid ⟨true,true,3⟩) := Cover.leaf _ kid21_bound
def cut : PartialAudit := .split 6 (4,true) (byPartialMove [
  .unresolved,
  .unresolved,
  .closed (.cycle 8 1 false 0),
  .closed (.cycle 7 1 false (-1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 7 1 false (-1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 5 2 true 0),
  .unresolved,
  .unresolved])
theorem checked : canonicalCheck 12 p 5 cut = true := by decide
def remaining := canonicalResiduals p 5 cut
theorem remaining_count : remaining.length = 20 := by decide
theorem root_entries : remaining.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide
theorem sound (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 12 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m :=
  canonicalSound 12 p 5 cut (by decide) support root nohalt checked m hm
theorem cover {B : Nat} (hB : 12 ≤ B)
    (hRest : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  rcases sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e he)
    exact quotientSafe hf (hRest e he).sound m hq
#print axioms kid02_cover
#print axioms kid03_cover
#print axioms kid15_cover
#print axioms kid21_cover
#print axioms remaining_count
#print axioms cover
end BB6.Agent28D116

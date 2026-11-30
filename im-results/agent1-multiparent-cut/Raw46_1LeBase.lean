import Agent46CanonicalCut
import Raw46Root
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1Raw46_1Le
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit BB6.Agent46CanonicalCut
open BB6.Agent12Raw46
/-- Exact C1=1LE first-level cylinder of the Canonical37 Raw46 residual. -/
def parent : PartialMachine := BB6.Agent12Raw46.child ⟨true,false,4⟩
theorem parent_table :
    tableOK parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 2,true => some (some ⟨true,false,4⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by decide
theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) := by
  simpa [parent, BB6.Agent12Raw46.child] using
    (refine_preserves_firstOne BB6.Agent12Raw46.parent (2,true)
      (some (⟨true,false,4⟩ : Move)) (by decide) BB6.Agent12Raw46.parent_root)
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  simpa [parent, BB6.Agent12Raw46.child] using
    (weightedTNFNoAssignedHalt_refine BB6.Agent12Raw46.parent (2,true)
      (⟨true,false,4⟩ : Move) BB6.Agent12Raw46.parent_nohalt)
theorem parent_support : TNFSupport parent 5 := by
  simpa [parent, BB6.Agent12Raw46.child] using
    (refine_support BB6.Agent12Raw46.parent (2,true)
      (⟨true,false,4⟩ : Move) 4 5 BB6.Agent12Raw46.parent_support
      (by decide) (by decide) (by decide))
theorem parent_firstQuery :
    (knownRun parent 7).map readSlot = some (4,false) := by decide
theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 7014 parent 7 (4,false) = true := by decide
theorem parent_query120000 :
    BB6.Agent10ZipAudit.zipQueryOK 120000 parent 7 (4,false) = true := by decide
def child (mv : Move) : PartialMachine := refine parent (4,false) (some mv)
theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 5 mv) := by
  change TNFSupport (child mv) (max 5 (mv.next.val+1))
  exact refine_support parent (4,false) mv 5 (max 5 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (4,false) (some mv) (by decide) parent_root
theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (4,false) mv parent_nohalt
theorem compatible_quotient_of_compatible (p : PartialMachine) (m : Machine)
    (hm : compatible p m) : TNFQuotientCompatible p m := by
  let e : StatePerm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,rfl,?_⟩
  have he : renameTable e m = m := by
    funext s
    rcases s with ⟨q,b⟩
    unfold renameTable
    change (m (q,b)).map (renameMove e) = m (q,b)
    cases h : m (q,b) with
    | none => rfl
    | some mv => cases mv <;> rfl
  rw [he]
  exact hm
end BB6.Agent1Raw46_1Le

#print axioms BB6.Agent1Raw46_1Le.parent_query
#print axioms BB6.Agent1Raw46_1Le.child_support

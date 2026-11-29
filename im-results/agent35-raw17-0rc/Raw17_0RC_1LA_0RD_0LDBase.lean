import Raw17Base
import Raw17FAR0LD
import Raw131Adapter

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent35Raw17_0RC_1LA_0RD_0LD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut
open BB6.Agent35Raw17FAR0LD

def p0 : PartialMachine := BB6.Agent1Raw17.child ⟨false,true,2⟩
def p1 : PartialMachine := refine p0 (2,true) (some ⟨true,false,0⟩)
def p2 : PartialMachine := refine p1 (0,true) (some ⟨false,true,3⟩)
def parent : PartialMachine := refine p2 (3,true) (some ⟨false,false,3⟩)

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine _ _ _ (weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _ (BB6.Agent1Raw17.child_nohalt _)))

theorem parent_support : TNFSupport parent 4 := by
  have h0 : TNFSupport p0 3 := BB6.Agent1Raw17.child_support ⟨false,true,2⟩
  have h1 : TNFSupport p1 3 := refine_support p0 (2,true) ⟨true,false,0⟩ 3 3 h0 (by decide) (by decide) (by decide)
  have h2 : TNFSupport p2 4 := refine_support p1 (0,true) ⟨false,true,3⟩ 3 4 h1 (by decide) (by decide) (by decide)
  exact refine_support p2 (3,true) ⟨false,false,3⟩ 4 4 h2 (by decide) (by decide) (by decide)

theorem parent_query : BB6.Agent10ZipAudit.zipQueryOK 1000 parent 12 (3,false) = true := by decide

def child (mv : Move) : PartialMachine := refine parent (3,false) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 4 mv) := by
  change TNFSupport (child mv) (max 4 (mv.next.val+1))
  exact refine_support parent (3,false) mv 4 (max 4 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) : child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (3,false) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (3,false) mv parent_nohalt
end BB6.Agent35Raw17_0RC_1LA_0RD_0LD

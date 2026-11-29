import Raw17Base
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- Raw17 with B1=0LC, C1=0RD, D0=0RD, D1=0LE, and E0=0RF; the next first query is F0. -/
def afterB1 : PartialMachine :=
  refine BB6.Agent1Raw17.parent (1,true) (some ⟨false,false,2⟩)

def afterC1 : PartialMachine :=
  refine afterB1 (2,true) (some ⟨false,true,3⟩)

def afterD0 : PartialMachine :=
  refine afterC1 (3,false) (some ⟨false,true,3⟩)

def afterD1 : PartialMachine :=
  refine afterD0 (3,true) (some ⟨false,false,4⟩)

def parent : PartialMachine :=
  refine afterD1 (4,false) (some ⟨false,true,5⟩)

theorem parent_root :
    parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _
      (weightedTNFNoAssignedHalt_refine _ _ _
        (weightedTNFNoAssignedHalt_refine _ _ _
          (weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent1Raw17.parent_nohalt))))

theorem parent_support : TNFSupport parent 6 := by
  have h1 : TNFSupport afterB1 3 :=
    refine_support BB6.Agent1Raw17.parent (1,true) ⟨false,false,2⟩ 3 3
      BB6.Agent1Raw17.parent_support (by decide) (by decide) (by decide)
  have h2 : TNFSupport afterC1 4 :=
    refine_support afterB1 (2,true) ⟨false,true,3⟩ 3 4 h1
      (by decide) (by decide) (by decide)
  have h3 : TNFSupport afterD0 4 :=
    refine_support afterC1 (3,false) ⟨false,true,3⟩ 4 4 h2
      (by decide) (by decide) (by decide)
  have h4 : TNFSupport afterD1 5 :=
    refine_support afterD0 (3,true) ⟨false,false,4⟩ 4 5 h3
      (by decide) (by decide) (by decide)
  exact refine_support afterD1 (4,false) ⟨false,true,5⟩ 5 6 h4
    (by decide) (by decide) (by decide)

theorem parent_query :
    BB6.Agent10ZipAudit.zipQueryOK 1000 parent 8 (5,false) = true := by decide

def child (mv : Move) : PartialMachine := refine parent (5,false) (some mv)

theorem child_support (mv : Move) : TNFSupport (child mv) (nextCut 6 mv) := by
  change TNFSupport (child mv) (max 6 (mv.next.val+1))
  exact refine_support parent (5,false) mv 6 (max 6 (mv.next.val+1)) parent_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem child_root (mv : Move) :
    child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne parent (5,false) (some mv) (by decide) parent_root

theorem child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (child mv) :=
  weightedTNFNoAssignedHalt_refine parent (5,false) mv parent_nohalt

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

end BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf

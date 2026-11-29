import Raw45SwapWeighted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45RootJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent24Raw45ZipHybrid BB6.Agent24Raw45SwapWeighted

def parent : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | _ => none

def child (w r : Bool) (q : Fin 6) : PartialMachine :=
  refine parent (1,true) (some ⟨w,r,q⟩)

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

/-- The fourteen independent first-level obligations. Four E/F conjugates and
six translated cycles need no input; the halting choice is checked at step 6. -/
structure Children : Prop where
  la : Cover (WeightedBound 10000) (child false false 0)
  lc : Cover (WeightedBound 10000) (child false false 2)
  ld : Cover (WeightedBound 10000) (child false false 3)
  le : Cover (WeightedBound 10000) (child false false 4)
  ra : Cover (WeightedBound 10000) (child false true 0)
  rc : Cover (WeightedBound 10000) (child false true 2)
  re : Cover (WeightedBound 10000) (child false true 4)
  l1a : Cover (WeightedBound 10000) (child true false 0)
  l1b : Cover (WeightedBound 10000) (child true false 1)
  l1c : Cover (WeightedBound 10000) (child true false 2)
  l1e : Cover (WeightedBound 10000) (child true false 4)
  r1a : Cover (WeightedBound 10000) (child true true 0)
  r1c : Cover (WeightedBound 10000) (child true true 2)
  r1e : Cover (WeightedBound 10000) (child true true 4)

def tree (h : Children) : Hybrid 10000 :=
  .split 6 (1,true) (byHybridMove [
    .covered (child false false 0) h.la,
    .closed (.cycle 7 7 false (1)),
    .covered (child false false 2) h.lc,
    .covered (child false false 3) h.ld,
    .covered (child false false 4) h.le,
    .covered (swapPartial (child false false 4)) (swapCover (by decide) h.le),
    .covered (child false true 0) h.ra,
    .closed (.cycle 1 7 true (1)),
    .covered (child false true 2) h.rc,
    .closed (.cycle 1 7 true (1)),
    .covered (child false true 4) h.re,
    .covered (swapPartial (child false true 4)) (swapCover (by decide) h.re),
    .covered (child true false 0) h.l1a,
    .covered (child true false 1) h.l1b,
    .covered (child true false 2) h.l1c,
    .closed (.cycle 5 2 true (1)),
    .covered (child true false 4) h.l1e,
    .covered (swapPartial (child true false 4)) (swapCover (by decide) h.l1e),
    .covered (child true true 0) h.r1a,
    .closed (.cycle 1 7 true (1)),
    .covered (child true true 2) h.r1c,
    .closed (.cycle 1 7 true (1)),
    .covered (child true true 4) h.r1e,
    .covered (swapPartial (child true true 4)) (swapCover (by decide) h.r1e)
  ])

theorem checked (h : Children) : check 10000 parent (tree h) = true := by rfl

theorem cover_of_children (h : Children) : Cover (WeightedBound 10000) parent :=
  sound 10000 parent (tree h) parent_root parent_nohalt (checked h)

#print axioms checked
#print axioms cover_of_children
end BB6.Agent24Raw45RootJoin

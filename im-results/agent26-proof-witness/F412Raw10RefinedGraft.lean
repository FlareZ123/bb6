import Raw10RefinedBox6
import F412TreeDepth5BoxGraft

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412Raw10RefinedGraft

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49BoxBridge BB6.Agent49Raw10RefinedCut
open BB6.Agent49Raw10RefinedBox5 BB6.Agent49Raw10RefinedBox7 BB6.Agent49Raw10RefinedBox6
open BB6.Agent13CrossRouteHeldLeaf109 BB6.Agent50RootFrontier BB6.Agent49Box
open BB6.Agent26F412F1Box BB6.Agent26F412TreeReduction

abbrev RBox := Box Slot Transition

/-- Add the 111 F412 partial-machine certificates to the *current* Agent49
    Raw10 refined cut, rather than to the older Agent17 rectangle decomposition. -/
def cutsWithF412 : List PartialMachine :=
  BB6.Agent49Raw10RefinedCut.cuts ++ fShort111Tables

def refinedWithF412 : List RBox :=
  BB6.Agent49BoxBridge.remainder BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cutsWithF412

/-- The residual rectangles after the existing accepted boxes and all F412
    short tables have been consumed. -/
def openBoxesWithF412 : List RBox :=
  refinedWithF412.filter fun r =>
    !BB6.RectCover.covered slots BB6.Agent49Raw10RefinedBox6.acceptedWith6 r

/-- Add the 112th A10LD parent, whose sole remaining leaf is discharged by
    the translating eight-step cycle below. -/
def cutsWithF412112 : List PartialMachine :=
  BB6.Agent49Raw10RefinedCut.cuts ++ fShort112Tables

def refinedWithF412112 : List RBox :=
  BB6.Agent49BoxBridge.remainder BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cutsWithF412112

def openBoxesWithF412112 : List RBox :=
  refinedWithF412112.filter fun r =>
    !BB6.RectCover.covered slots BB6.Agent49Raw10RefinedBox6.acceptedWith6 r

theorem refinedWithF412_exact (m : Machine) :
    (∃ r ∈ refinedWithF412, Fits r m) ↔
      compatible BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC m ∧
        ∀ q ∈ cutsWithF412, ¬ compatible q m := by
  exact BB6.Agent49BoxBridge.remainder_exact BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cutsWithF412 m

private theorem liftBound {b B : Nat} (h : b ≤ B) (m : Machine)
    (hm : WeightedBound b m) : WeightedBound B m := by
  intro k d hk hd
  exact Nat.le_trans (hm k d hk hd) h

/-- The existing Box5/7/6 source-accepted rectangles remain valid after
    adding the F412 cuts. -/
theorem acceptedWith6_bounds (B : Nat) (hB : 10008 ≤ B) :
    ∀ r ∈ BB6.Agent49Raw10RefinedBox6.acceptedWith6,
      ∀ m : Machine, Fits r m → WeightedBound B m := by
  exact BB6.Agent49Raw10RefinedBox6.add6_bounds B (by omega) _
    (BB6.Agent49Raw10RefinedBox7.add7_bounds B (by omega)
      (BB6.Agent49Raw10RefinedBox5.add5 BB6.Agent49Raw10RefinedCut.accepted)
      (BB6.Agent49Raw10RefinedBox5.add5_bounds B (by omega)
        BB6.Agent49Raw10RefinedCut.accepted
        (BB6.Agent49Raw10RefinedCut.accepted_bounds B (by omega))))

/-- The final F412 leaf is a translating cycle: every compatible completion
    returns to D0 two cells to the right after eight steps, while the retained
    right half-line is unchanged. In particular, the unassigned E1 transition
    is never queried. -/
theorem fOpenLeaf_zipCycle :
    BB6Coverage.Agent10ZipAudit.zipCycle
      BB6.Agent26F412TreeReduction.fOpenLeaf 8 8 true 0 = true := by
  decide +kernel

theorem fOpenLeaf_never (m : Machine)
    (hm : compatible BB6.Agent26F412TreeReduction.fOpenLeaf m) : NeverHalts m :=
  BB6Coverage.Agent10ZipAudit.zipCycle_sound
    BB6.Agent26F412TreeReduction.fOpenLeaf 8 8 true 0 (by decide)
    fOpenLeaf_zipCycle m hm

theorem fOpenLeaf_weighted (B : Nat) :
    ∀ m : Machine, compatible BB6.Agent26F412TreeReduction.fOpenLeaf m →
      WeightedBound B m := by
  intro m hm
  exact weighted_never B m (fOpenLeaf_never m hm)

/-- Conditional Cover of the actual Agent49 Raw10 B0=1LC parent, with the
    F412 111-table certificate family subtracted before residual rectangles
    are enumerated. The only remaining obligations are the residual open boxes. -/
def parentCoverWithF412 (B : Nat) (hB : 10008 ≤ B)
    (hOpen : ∀ r ∈ openBoxesWithF412, ∀ m : Machine,
      Fits r m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC := by
  apply BB6.Agent49BoxBridge.coverFromRemainder B BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cutsWithF412
  · intro q hq m hm
    change q ∈ BB6.Agent49Raw10RefinedCut.cuts ++ fShort111Tables at hq
    rcases List.mem_append.mp hq with hbase | hF412
    · change q ∈ sideTables ++
        [held, BB6.Agent13Raw10FixedLeaves.cycleTable,
          BB6.Agent13Raw10FixedLeaves.haltTable] at hbase
      rcases List.mem_append.mp hbase with hs | ht
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
        exact liftBound (by omega : 7014 ≤ B) m
          (b0_1lcSideWitnesses_safe w hw m hm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact held_weighted B m hm
        · exact (BB6.Agent13Raw10FixedLeaves.cycle_cover B).sound m hm
        · exact liftBound (by omega : 8 ≤ B) m
            (BB6.Agent13Raw10FixedLeaves.halt_cover.sound m hm)
    · exact fShort111Tables_sound B hB q hF412 m hm
  · intro r hr m hm
    change ∀ r ∈ refinedWithF412, ∀ m : Machine,
      Fits r m → WeightedBound B m
    apply BB6.RectCover.consume slots slots_complete
      BB6.Agent49Raw10RefinedBox6.acceptedWith6 refinedWithF412
      (WeightedBound B) (acceptedWith6_bounds B hB)
    intro r hr hfalse m hm
    have hmem : r ∈ openBoxesWithF412 := by
      apply List.mem_filter.mpr
      exact ⟨hr, by simp [openBoxesWithF412, hfalse]⟩
    exact hOpen r hmem m hm

/-- Cardinality and full-machine-volume diagnostics for the refined frontier.
    The rectangles are pairwise disjoint by remainder_disjoint. -/
def boxVolume (r : RBox) : Nat :=
  slots.foldl (fun n s => n * (r s).length) 1

def openVolumeBaseline : Nat :=
  (BB6.Agent49Raw10RefinedCut.openBoxes
    BB6.Agent49Raw10RefinedBox6.acceptedWith6).map boxVolume |>.sum

def openVolumeWithF412 : Nat :=
  (openBoxesWithF412.map boxVolume).sum

#eval BB6.RectCover.covered slots BB6.Agent49Raw10RefinedBox6.acceptedWith6
  (BB6.Agent49BoxBridge.boxOf BB6.Agent26F412TreeReduction.fOpenLeaf)
#eval BB6.RectCover.covered slots
  (BB6.Agent49Raw10RefinedCut.openBoxes BB6.Agent49Raw10RefinedBox6.acceptedWith6)
  (BB6.Agent49BoxBridge.boxOf BB6.Agent26F412TreeReduction.fOpenLeaf)
#eval BB6.RectCover.covered slots openBoxesWithF412
  (BB6.Agent49BoxBridge.boxOf BB6.Agent26F412TreeReduction.fOpenLeaf)
#eval (BB6.Agent49Raw10RefinedCut.openBoxes
  BB6.Agent49Raw10RefinedBox6.acceptedWith6).length
#eval openBoxesWithF412.length
#eval openVolumeBaseline
#eval openVolumeWithF412

#print axioms refinedWithF412_exact
#print axioms acceptedWith6_bounds
/-- The 112-table F412 family closes the formerly open leaf by the
    eight-step translating-cycle certificate; only the new residual boxes
    remain as hypotheses. -/
def parentCoverWithF412112 (B : Nat) (hB : 10008 ≤ B)
    (hOpen : ∀ r ∈ openBoxesWithF412112, ∀ m : Machine,
      Fits r m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC := by
  apply BB6.Agent49BoxBridge.coverFromRemainder B
    BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC cutsWithF412112
  · intro q hq m hm
    change q ∈ BB6.Agent49Raw10RefinedCut.cuts ++ fShort112Tables at hq
    rcases List.mem_append.mp hq with hbase | hF412
    · change q ∈ sideTables ++
        [held, BB6.Agent13Raw10FixedLeaves.cycleTable,
          BB6.Agent13Raw10FixedLeaves.haltTable] at hbase
      rcases List.mem_append.mp hbase with hs | ht
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
        exact liftBound (by omega : 7014 ≤ B) m
          (b0_1lcSideWitnesses_safe w hw m hm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact held_weighted B m hm
        · exact (BB6.Agent13Raw10FixedLeaves.cycle_cover B).sound m hm
        · exact liftBound (by omega : 8 ≤ B) m
            (BB6.Agent13Raw10FixedLeaves.halt_cover.sound m hm)
    · exact fShort112Tables_sound B hB fOpenLeaf_weighted q hF412 m hm
  · intro r hr m hm
    change ∀ r ∈ refinedWithF412112, ∀ m : Machine,
      Fits r m → WeightedBound B m
    apply BB6.RectCover.consume slots slots_complete
      BB6.Agent49Raw10RefinedBox6.acceptedWith6 refinedWithF412112
      (WeightedBound B) (acceptedWith6_bounds B hB)
    intro r hr hfalse m hm
    have hmem : r ∈ openBoxesWithF412112 := by
      apply List.mem_filter.mpr
      exact ⟨hr, by simp [openBoxesWithF412112, hfalse]⟩
    exact hOpen r hmem m hm

/-- Cardinality and weighted-volume comparison after closing the final leaf. -/
def openVolumeWithF412112 : Nat :=
  (openBoxesWithF412112.map boxVolume).sum

#eval BB6Coverage.Agent10ZipAudit.zipCycle
  BB6.Agent26F412TreeReduction.fOpenLeaf 8 8 true 0
#eval openBoxesWithF412112.length
#eval openVolumeWithF412112

#print axioms parentCoverWithF412
#print axioms fOpenLeaf_never
#print axioms parentCoverWithF412112

end BB6.Agent26F412Raw10RefinedGraft

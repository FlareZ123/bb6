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
#print axioms parentCoverWithF412

end BB6.Agent26F412Raw10RefinedGraft

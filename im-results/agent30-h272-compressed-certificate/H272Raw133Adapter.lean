import H272CutUpper
import HardRootChecks
import Raw133Base

/-! Exact receiving interface for the source-checked H272 rank-cut Cover.
The arithmetic WindowSafe premise remains explicit until the full sieve
is kernel checked; the parent route does not depend on the exact halt count. -/
namespace H272Raw133Adapter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6.Agent8TNFPath BB6.Agent19HardRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev source : Machine := H272EndpointCover.h272
abbrev leafTable : PartialMachine := forgetHaltRows source

def schedule : List (Nat × Slot) :=
  [(1,(1,false)), (2,(2,false)), (3,(3,false)), (4,(4,false)),
   (5,(0,true)), (6,(5,true)), (8,(1,true)), (11,(2,true)),
   (17,(5,false)), (19,(4,true))]

theorem path : FirstHolePath leafTable 6 :=
  checked_from_root _ schedule (by decide +kernel)

theorem parent : compatible BB6.Agent1Raw133.parent source :=
  (parentCheck_iff _ _).mp (by decide +kernel)

theorem child : compatible (BB6.Agent1Raw133.child ⟨false,false,0⟩) source :=
  (parentCheck_iff _ _).mp (by decide +kernel)

theorem leaf_child : ∀ m, compatible leafTable m →
    compatible (BB6.Agent1Raw133.child ⟨false,false,0⟩) m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) child

/-- A proof-carrying leaf at the generous rank-cut bound. -/
def cutOfCover (hc : Cover (WeightedBound (2^280)) leafTable) :
    BB6.Agent46CanonicalCut.Cut :=
  .bounded leafTable (2^280) hc.sound

theorem cut_check (hc : Cover (WeightedBound (2^280)) leafTable)
    (B : Nat) (hb : 2^280≤B) :
    BB6.Agent46CanonicalCut.check B leafTable 6 (cutOfCover hc)=true := by
  have ht : BB6.Agent31ThreeHole.tableOK leafTable leafTable=true := by decide +kernel
  simp [cutOfCover, BB6.Agent46CanonicalCut.check, ht, hb]

theorem cut_residuals (hc : Cover (WeightedBound (2^280)) leafTable) :
    BB6.Agent46CanonicalCut.residuals leafTable 6 (cutOfCover hc)=[] := rfl

/-- Ready to instantiate with the kernel-accepted WindowSafe theorem.
No assertion that the authentic trajectory actually halts is needed. -/
def cutOfWindows (hw : H272CutCrossing.WindowSafe) :
    BB6.Agent46CanonicalCut.Cut :=
  cutOfCover (H272CutUpper.cover_of_windows hw _ (Nat.le_refl _))

theorem window_cut_check (hw : H272CutCrossing.WindowSafe)
    (B : Nat) (hb : 2^280≤B) :
    BB6.Agent46CanonicalCut.check B leafTable 6 (cutOfWindows hw)=true :=
  cut_check _ B hb

#print axioms path
#print axioms parent
#print axioms child
#print axioms leaf_child
#print axioms cut_check
#print axioms cut_residuals
#print axioms window_cut_check
end H272Raw133Adapter

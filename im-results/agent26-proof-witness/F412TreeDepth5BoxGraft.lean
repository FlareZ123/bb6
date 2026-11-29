import F412Depth6TwoBoxGraft
import F412TreeDepth5Reduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1Box
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412Depth6TwoBox BB6.Agent26F412TreeReduction BB6.Agent26F412F1Reduction
open BB6.Agent49Box BB6.Agent49BoxBridge BB6.Agent17Raw10CombinedConsumer

def fTreeClosedTables : List PartialMachine := fTreeClosed.map fun e => fChild e.1 e.2
def fF1ClosedTables : List PartialMachine := fF1Closed.map fun e => fChild e.1 e.2

/-- 91 prior/proved cuts, 14 additional A1 parents, 6 F1 parents.
The sole incomplete A1 parent is handled by a separate explicit premise. -/
def fShort111Tables : List PartialMachine :=
  fShort91Tables ++ fTreeClosedTables ++ fF1ClosedTables

theorem fShort111Tables_length : fShort111Tables.length = 111 := by decide

theorem fShort111Tables_sound (B : Nat) (hB : 10008 ≤ B)
    (p : PartialMachine) (hp : p ∈ fShort111Tables)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases List.mem_append.mp hp with hleft | hF1
  · rcases List.mem_append.mp hleft with h91 | hA1
    · exact fShort91Tables_sound B (by omega) p h91 m hm
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hA1
      exact fTreeClosed_sound B hB e he m hm
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hF1
    exact fF1Closed_sound B hB e he m hm

def raw10Short111Remainder : List (Box Slot Transition) :=
  graftBoxes raw10RemainderWithCycleAndHalt fShort111Tables

theorem raw10Short111Remainder_exact (m : Machine) :
    (∃ r ∈ raw10Short111Remainder, Fits r m) ↔
      (∃ r ∈ raw10RemainderWithCycleAndHalt, Fits r m) ∧
      ∀ p ∈ fShort111Tables, ¬ compatible p m :=
  graftBoxes_exact _ _ m

theorem raw10Short111Remainder_disjoint :
    raw10Short111Remainder.Pairwise Disjoint :=
  graftBoxes_disjoint _ _ raw10RemainderWithCycleAndHalt_disjoint

def raw10CoverWithF412Short111 (B : Nat) (hB : 10008 ≤ B)
    (hHeld : ∀ m, compatible held m → WeightedBound B m)
    (hOpen : ∀ r ∈ raw10Short111Remainder,
      ∀ m, Fits r m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC :=
  raw10CoverWithCycleAndHalt B (by omega) hHeld
    (graftBoxes_consume B _ _ (fShort111Tables_sound B hB) hOpen)

/-- Subtract the full A1=0LD parent from the rectangles, replacing it by the
single unresolved cylinder supplied through hLeaf. No large-clock premise. -/
def fShort112Tables : List PartialMachine :=
  fShort111Tables ++ [BB6.Agent26F412TreeA10LD.parent]

theorem fShort112Tables_sound (B : Nat) (hB : 10008 ≤ B)
    (hLeaf : ∀ m, compatible fOpenLeaf m → WeightedBound B m)
    (p : PartialMachine) (hp : p ∈ fShort112Tables)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases List.mem_append.mp hp with h111 | hLD
  · exact fShort111Tables_sound B hB p h111 m hm
  · have he : p = BB6.Agent26F412TreeA10LD.parent := by simpa using hLD
    subst p
    rcases BB6.Agent26F412TreeA10LD.parent_disposition B hB m hm with hb | hl
    · exact hb
    · exact hLeaf m hl

def raw10Short112Remainder : List (Box Slot Transition) :=
  graftBoxes raw10RemainderWithCycleAndHalt fShort112Tables

theorem raw10Short112Remainder_exact (m : Machine) :
    (∃ r ∈ raw10Short112Remainder, Fits r m) ↔
      (∃ r ∈ raw10RemainderWithCycleAndHalt, Fits r m) ∧
      ∀ p ∈ fShort112Tables, ¬ compatible p m :=
  graftBoxes_exact _ _ m

def raw10CoverWithF412Short112Leaf (B : Nat) (hB : 10008 ≤ B)
    (hHeld : ∀ m, compatible held m → WeightedBound B m)
    (hLeaf : ∀ m, compatible fOpenLeaf m → WeightedBound B m)
    (hOpen : ∀ r ∈ raw10Short112Remainder,
      ∀ m, Fits r m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent13CrossRouteHeldLeaf109.firstOneB0_1LC :=
  raw10CoverWithCycleAndHalt B (by omega) hHeld
    (graftBoxes_consume B _ _ (fShort112Tables_sound B hB hLeaf) hOpen)

#print axioms fShort111Tables_sound
#print axioms raw10Short111Remainder_exact
#print axioms raw10CoverWithF412Short111
#print axioms raw10Short112Remainder_exact
#print axioms raw10CoverWithF412Short112Leaf
end BB6.Agent26F412F1Box

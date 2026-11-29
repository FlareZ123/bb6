import Canonical38RootSiblingCanonicalRefinement
import RootFrontier
import WeightedTNF
import WeightedTNFCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47RootSiblingSecondHole

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent50RootFrontier
open BB6.Agent47RootSiblingSweep
open BB6.Agent47CanonicalFrontier
open BB6.Agent47Canonical38RootSiblingRefinement
open BB6.Agent50Canonical38SiblingQuotient
open BB6.Agent50TNFPilot

abbrev Entry := List Move × PartialMachine

/-- Reproducible second-hole locations for the 61 canonical first-hole children. -/
structure SecondHoleDatum where
  parent : Move
  child : Move
  step : Nat
  slot : Slot

def secondHoleData : List SecondHoleDatum := [
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, step := 4, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, step := 5, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, step := 5, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, step := 3, slot := (-1, true) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, step := 5, slot := (-1, true) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, step := 5, slot := (-1, true) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, step := 3, slot := (-1, true) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 0⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, step := 4, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, step := 4, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, step := 4, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, step := 4, slot := (-1, true) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 0⟩, step := 4, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, step := 4, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, step := 4, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, step := 4, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, step := 4, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, step := 3, slot := (-1, true) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, step := 3, slot := (-1, false) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, step := 3, slot := (-1, true) }
]

def secondHoleDatumFor (parent child : Move) : Option SecondHoleDatum :=
  secondHoleData.find? (fun d => decide (d.parent = parent ∧ d.child = child))

def secondHoleStep (parent child : Move) : Nat :=
  (secondHoleDatumFor parent child).map (fun d => d.step) |>.getD 0

def secondHoleSlot (parent child : Move) : Slot :=
  (secondHoleDatumFor parent child).map (fun d => d.slot) |>.getD (0, false)

def secondHoleConfig (parent child : Move) : Config :=
  (knownRun (rootSiblingChild parent child) (secondHoleStep parent child)).getD blank

def secondGrandchild (parent child grandchild : Move) : PartialMachine :=
  refine (rootSiblingChild parent child) (readSlot (secondHoleConfig parent child)) (some grandchild)

structure SecondHoleGraft where
  parent : Move
  child : Move
  hparent : parent ∈ rootLevelMoves
  hrun : knownRun (rootSiblingChild parent child) (secondHoleStep parent child) =
    some (secondHoleConfig parent child)
  hslot : readSlot (secondHoleConfig parent child) = secondHoleSlot parent child
  hhole : rootSiblingChild parent child (readSlot (secondHoleConfig parent child)) = none
  hweight : ∀ d ∈ possibleDelays
    (refine (rootSiblingChild parent child) (readSlot (secondHoleConfig parent child)) none) 0,
      d + secondHoleStep parent child + 1 ≤ 6766859

def secondHoleGrafts : List SecondHoleGraft := [
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, hparent := by decide,
    hrun := by decide, hslot := by decide, hhole := by decide, hweight := by decide }
]

theorem secondHoleGrafts_count : secondHoleGrafts.length = 61 := by decide

theorem secondHoleGrafts_pairs :
    List.Perm (secondHoleGrafts.map (fun g => (g.parent, g.child)))
      (liveRootParents.flatMap (fun parent =>
        (canonicalSiblingReplacement parent).map
          (fun e => (parent, e.1.headD (⟨false, false, 0⟩ : Move)))) := by
  decide

structure SecondWitness where
  parent : Move
  child : Move
  grandchild : Move
  witness : ResidualNonhaltWitness

def secondWitnessCheck (w : SecondWitness) : Bool :=
  residualWitnessOK (secondGrandchild w.parent w.child w.grandchild) w.witness

def secondWitnessChunk0 : List SecondWitness := [
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 7 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 0 7 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 0 7 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) }
]

def secondWitnessChunk1 : List SecondWitness := [
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (1 : Int) }
]

def secondWitnessChunk2 : List SecondWitness := [
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk3 : List SecondWitness := [
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 8 true (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 2 5 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 4 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 5 3 true (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 4 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 2 4 false (0 : Int) }
]

def secondWitnessChunk4 : List SecondWitness := [
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 4 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 5 6 true (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 4 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 9 3 true (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 4 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 8 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 3 true (1 : Int) }
]

def secondWitnessChunk5 : List SecondWitness := [
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 2 4 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 1 6 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 4 false (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 5 2 true (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 4 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 7 3 true (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 4 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 5 5 true (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk6 : List SecondWitness := [
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 3 true (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk7 : List SecondWitness := [
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 0⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 6 false (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 7 true (-1 : Int) }
]

def secondWitnessChunk8 : List SecondWitness := [
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 3 3 false (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 4 5 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 6 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 2 4 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 6 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 4 2 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) }
]

def secondWitnessChunk9 : List SecondWitness := [
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 0⟩, witness := .side 2 3 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 4 1 false (2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) }
]

def secondWitnessChunk10 : List SecondWitness := [
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk11 : List SecondWitness := [
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 0 6 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 4 1 false (2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (0 : Int) }
]

def secondWitnessChunk12 : List SecondWitness := [
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 6 false (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 8 true (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 3 3 false (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 4 6 true (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 6 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 2 4 true (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 6 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 4 2 true (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, false, 0⟩, witness := .side 3 5 false (1 : Int) }
]

def secondWitnessChunk13 : List SecondWitness := [
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 0 9 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, false, 1⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) }
]

def secondWitnessChunk14 : List SecondWitness := [
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 4 1 false (2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) }
]

def secondWitnessChunk15 : List SecondWitness := [
  { parent := ⟨true, false, 1⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨true, false, 1⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (-2 : Int) }
]

def secondWitnessChunk16 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 4 1 true (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, true, 2⟩, witness := .side 4 1 true (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (1 : Int) }
]

def secondWitnessChunk17 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 4 1 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 2⟩, witness := .side 4 1 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 4 true (-2 : Int) }
]

def secondWitnessChunk18 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 2 5 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (-1 : Int) }
]

def secondWitnessChunk19 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) }
]

def secondWitnessChunk20 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 3 2 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 3 1 true (1 : Int) }
]

def secondWitnessChunk21 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 3 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk22 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 3⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, false, 3⟩, witness := .side 3 1 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨true, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) }
]

def secondWitnessChunk23 : List SecondWitness := [
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, false, 2⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 1⟩, witness := .side 5 5 false (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 4 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) }
]

def secondWitnessChunk24 : List SecondWitness := [
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 1 4 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 4 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 6 1 false (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 1⟩, witness := .side 6 1 false (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 2 true (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (0 : Int) }
]

def secondWitnessChunk25 : List SecondWitness := [
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 5 1 false (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 5 1 false (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 5 1 false (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 3 2 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 6 1 false (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 2 true (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 5 1 false (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 7 1 false (3 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 5 1 false (-1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 5 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk26 : List SecondWitness := [
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 2⟩, witness := .side 2 2 true (2 : Int) }
]

def secondWitnessChunk27 : List SecondWitness := [
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 2⟩, witness := .side 2 2 true (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (3 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (3 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (1 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 2⟩, witness := .side 2 2 true (2 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 3⟩, witness := .side 3 1 true (3 : Int) },
  { parent := ⟨false, true, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 3⟩, witness := .side 3 1 true (3 : Int) }
]

def secondWitnessChunk28 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, false, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨false, false, 2⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 0⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 2 true (0 : Int) }
]

def secondWitnessChunk29 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) }
]

def secondWitnessChunk30 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (-2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, grandchild := ⟨false, false, 2⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 1⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 2 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) }
]

def secondWitnessChunk31 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 6 1 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 8 1 true (-2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 4 2 false (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 4 2 false (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 4 1 false (2 : Int) }
]

def secondWitnessChunk32 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 4 1 true (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 4 1 false (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 4 1 true (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 1⟩, witness := .side 3 2 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 2 3 false (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 5 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 5 true (0 : Int) }
]

def secondWitnessChunk33 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, false, 2⟩, witness := .side 3 2 true (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨false, true, 2⟩, witness := .side 4 1 true (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 2⟩, grandchild := ⟨true, true, 2⟩, witness := .side 4 1 true (2 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨false, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, false, 3⟩, grandchild := ⟨true, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) }
]

def secondWitnessChunk34 : List SecondWitness := [
  { parent := ⟨true, false, 2⟩, child := ⟨false, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, false, 0⟩, witness := .side 0 4 false (1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, true, 2⟩, witness := .side 2 2 true (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨false, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, false, 3⟩, grandchild := ⟨true, false, 3⟩, witness := .side 3 1 false (-1 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨false, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 0⟩, witness := .side 0 4 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, true, 1⟩, witness := .side 1 3 true (0 : Int) },
  { parent := ⟨true, false, 2⟩, child := ⟨true, true, 3⟩, grandchild := ⟨true, false, 2⟩, witness := .side 2 2 true (0 : Int) }
]

theorem secondWitnessChunk0OK : secondWitnessChunk0.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk1OK : secondWitnessChunk1.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk2OK : secondWitnessChunk2.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk3OK : secondWitnessChunk3.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk4OK : secondWitnessChunk4.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk5OK : secondWitnessChunk5.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk6OK : secondWitnessChunk6.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk7OK : secondWitnessChunk7.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk8OK : secondWitnessChunk8.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk9OK : secondWitnessChunk9.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk10OK : secondWitnessChunk10.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk11OK : secondWitnessChunk11.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk12OK : secondWitnessChunk12.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk13OK : secondWitnessChunk13.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk14OK : secondWitnessChunk14.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk15OK : secondWitnessChunk15.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk16OK : secondWitnessChunk16.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk17OK : secondWitnessChunk17.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk18OK : secondWitnessChunk18.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk19OK : secondWitnessChunk19.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk20OK : secondWitnessChunk20.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk21OK : secondWitnessChunk21.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk22OK : secondWitnessChunk22.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk23OK : secondWitnessChunk23.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk24OK : secondWitnessChunk24.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk25OK : secondWitnessChunk25.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk26OK : secondWitnessChunk26.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk27OK : secondWitnessChunk27.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk28OK : secondWitnessChunk28.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk29OK : secondWitnessChunk29.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk30OK : secondWitnessChunk30.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk31OK : secondWitnessChunk31.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk32OK : secondWitnessChunk32.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk33OK : secondWitnessChunk33.all secondWitnessCheck = true := by decide
theorem secondWitnessChunk34OK : secondWitnessChunk34.all secondWitnessCheck = true := by decide

def secondWitnesses : List SecondWitness :=
  secondWitnessChunk0 ++
  secondWitnessChunk1 ++
  secondWitnessChunk2 ++
  secondWitnessChunk3 ++
  secondWitnessChunk4 ++
  secondWitnessChunk5 ++
  secondWitnessChunk6 ++
  secondWitnessChunk7 ++
  secondWitnessChunk8 ++
  secondWitnessChunk9 ++
  secondWitnessChunk10 ++
  secondWitnessChunk11 ++
  secondWitnessChunk12 ++
  secondWitnessChunk13 ++
  secondWitnessChunk14 ++
  secondWitnessChunk15 ++
  secondWitnessChunk16 ++
  secondWitnessChunk17 ++
  secondWitnessChunk18 ++
  secondWitnessChunk19 ++
  secondWitnessChunk20 ++
  secondWitnessChunk21 ++
  secondWitnessChunk22 ++
  secondWitnessChunk23 ++
  secondWitnessChunk24 ++
  secondWitnessChunk25 ++
  secondWitnessChunk26 ++
  secondWitnessChunk27 ++
  secondWitnessChunk28 ++
  secondWitnessChunk29 ++
  secondWitnessChunk30 ++
  secondWitnessChunk31 ++
  secondWitnessChunk32 ++
  secondWitnessChunk33 ++
  secondWitnessChunk34

theorem secondWitnessesOK : secondWitnesses.all secondWitnessCheck = true := by
  simp [secondWitnesses, secondWitnessChunk0OK, secondWitnessChunk1OK, secondWitnessChunk2OK, secondWitnessChunk3OK, secondWitnessChunk4OK, secondWitnessChunk5OK, secondWitnessChunk6OK, secondWitnessChunk7OK, secondWitnessChunk8OK, secondWitnessChunk9OK, secondWitnessChunk10OK, secondWitnessChunk11OK, secondWitnessChunk12OK, secondWitnessChunk13OK, secondWitnessChunk14OK, secondWitnessChunk15OK, secondWitnessChunk16OK, secondWitnessChunk17OK, secondWitnessChunk18OK, secondWitnessChunk19OK, secondWitnessChunk20OK, secondWitnessChunk21OK, secondWitnessChunk22OK, secondWitnessChunk23OK, secondWitnessChunk24OK, secondWitnessChunk25OK, secondWitnessChunk26OK, secondWitnessChunk27OK, secondWitnessChunk28OK, secondWitnessChunk29OK, secondWitnessChunk30OK, secondWitnessChunk31OK, secondWitnessChunk32OK, secondWitnessChunk33OK, secondWitnessChunk34OK]

theorem secondWitnesses_count : secondWitnesses.length = 417 := by decide

def secondHasWitness (parent child grandchild : Move) : Bool :=
  secondWitnesses.any (fun w =>
    decide (w.parent = parent ∧ w.child = child ∧ w.grandchild = grandchild))

theorem secondHasWitness_sound (parent child grandchild : Move)
    (h : secondHasWitness parent child grandchild = true) :
    ∀ m, compatible (secondGrandchild parent child grandchild) m → NeverHalts m := by
  unfold secondHasWitness at h
  rcases List.any_eq_true.mp h with ⟨w, hw, hpair⟩
  have hpair' : w.parent = parent ∧ w.child = child ∧ w.grandchild = grandchild :=
    of_decide_eq_true hpair
  rcases hpair' with ⟨rfl, rfl, rfl⟩
  have hOK : secondWitnessCheck w = true :=
    (List.all_eq_true.mp secondWitnessesOK) w hw
  exact residualWitnessOK_sound (secondGrandchild w.parent w.child w.grandchild)
    w.witness hOK

/-- All four A/B rows are assigned and point back into {A,B}. -/
def twoStateClosed (p : PartialMachine) : Prop :=
  ∀ q : Fin 6, q.val < 2 → ∀ b : Bool,
    ∃ mv ∈ allMoves, p (q, b) = some (some mv) ∧ mv.next.val < 2

def twoStateClosedCheck (p : PartialMachine) : Bool :=
  decide (twoStateClosed p)

/-- The four residuals whose four A/B transitions close a forward-invariant
    two-state subsystem. -/
structure SecondTwoStateBranch where
  parent : Move
  child : Move
  grandchild : Move

def secondTwoStateBranches : List SecondTwoStateBranch := [
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨false, true, 1⟩ },
  { parent := ⟨false, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 1⟩ },
  { parent := ⟨true, false, 0⟩, child := ⟨true, false, 0⟩, grandchild := ⟨true, true, 1⟩ },
  { parent := ⟨true, false, 0⟩, child := ⟨false, false, 1⟩, grandchild := ⟨false, true, 0⟩ }
]

theorem secondTwoStateBranches_count : secondTwoStateBranches.length = 4 := by decide

theorem secondTwoStateBranchesOK :
    secondTwoStateBranches.all (fun b =>
      twoStateClosedCheck (secondGrandchild b.parent b.child b.grandchild)) = true := by
  decide

theorem twoStateKnownRunForever (p : PartialMachine) (h : twoStateClosed p) :
    weightedTNFKnownRunForever p := by
  have hrun : ∀ n, ∃ c, knownRun p n = some c ∧ c.state.val < 2 := by
    intro n
    induction n with
    | zero => exact ⟨blank, rfl, by decide⟩
    | succ n ih =>
        rcases ih with ⟨c, hc, hstate⟩
        obtain ⟨mv, _hmvMem, hmv, hnext⟩ := h c.state hstate (c.tape c.head)
        refine ⟨applyMove c mv, ?_, hnext⟩
        simp [knownRun, hc, knownStep, readSlot, hmv]
  intro n
  rcases hrun n with ⟨c, hc, _⟩
  exact ⟨c, hc⟩

theorem twoStateNever (p : PartialMachine) (h : twoStateClosed p) :
    ∀ m, compatible p m → NeverHalts m :=
  weightedTNFKnownRunForever_sound p (twoStateKnownRunForever p h)

def secondClosed (parent child grandchild : Move) : Bool :=
  secondHasWitness parent child grandchild ||
    twoStateClosedCheck (secondGrandchild parent child grandchild)

theorem secondClosed_sound (parent child grandchild : Move)
    (h : secondClosed parent child grandchild = true) :
    ∀ m, compatible (secondGrandchild parent child grandchild) m → NeverHalts m := by
  have h' : secondHasWitness parent child grandchild = true ∨
      twoStateClosedCheck (secondGrandchild parent child grandchild) = true :=
    Bool.or_eq_true.mp h
  rcases h' with hW | hT
  · exact secondHasWitness_sound parent child grandchild hW
  · exact twoStateNever (secondGrandchild parent child grandchild)
      (of_decide_eq_true hT)

def rootSiblingChildPath (parent child : Move) (hp : parent ∈ rootLevelMoves) :
    RawRootPath (rootSiblingChild parent child) :=
  RawRootPath.step (mv := child) (rootSiblingParentPath parent)
    (rootSiblingKnownRunTwo parent) (rootSiblingFirstHole parent hp)

def secondCut (g : SecondHoleGraft) : Nat :=
  max (siblingCut g.parent) (g.child.next.val + 1)

def secondCanonicalBranchCount : Nat :=
  (secondHoleGrafts.map fun g =>
    (allMoves.filter fun mv => canonicalAddress (secondCut g) [mv]).length).sum

def secondClosedCanonicalBranchCount : Nat :=
  (secondHoleGrafts.map fun g =>
    (allMoves.filter fun mv =>
      secondClosed g.parent g.child mv && canonicalAddress (secondCut g) [mv]).length).sum

theorem secondCanonicalBranchCount_eq : secondCanonicalBranchCount = 984 := by decide

theorem secondClosedCanonicalBranchCount_eq :
    secondClosedCanonicalBranchCount = 421 := by decide

theorem secondNoncanonicalBranchCount_eq :
    allMoves.length * secondHoleGrafts.length - secondCanonicalBranchCount = 480 := by decide

theorem rootSiblingChild_support (g : SecondHoleGraft) :
    TNFSupport (rootSiblingChild g.parent g.child) (secondCut g) := by
  have hparent : TNFSupport (rootSiblingParent g.parent) (siblingCut g.parent) :=
    rootSiblingParent_support g.parent
  have hle : siblingCut g.parent ≤ secondCut g := Nat.le_max_left _ _
  have hslot0 : (readSlot (rootSiblingAfterTwo g.parent)).1.val < siblingCut g.parent := by
    exact knownRun_support (rootSiblingParent g.parent) (siblingCut g.parent)
      (by omega) hparent 2 (rootSiblingAfterTwo g.parent) (rootSiblingKnownRunTwo g.parent)
  have hslot : (readSlot (rootSiblingAfterTwo g.parent)).1.val < secondCut g :=
    Nat.lt_of_lt_of_le hslot0 hle
  have hmove : g.child.next.val < secondCut g := by
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  simpa [secondCut, rootSiblingChild] using
    refine_support (rootSiblingParent g.parent) (readSlot (rootSiblingAfterTwo g.parent))
      g.child (siblingCut g.parent) (secondCut g) hparent hle hslot hmove

def secondFrontier (g : SecondHoleGraft) :
    RootedFrontier 6766859 (rootSiblingChild g.parent g.child) :=
  RootedFrontier.expand
    (rootSiblingChildPath g.parent g.child g.hparent)
    g.hrun g.hhole g.hweight
    (fun grandchild =>
      if hclosed : secondClosed g.parent g.child grandchild = true then
        RootedFrontier.closed
          (RawRootPath.step (mv := grandchild)
            (rootSiblingChildPath g.parent g.child g.hparent) g.hrun g.hhole)
          (WeightedTNFCertificate.nonhalt
            (refine_preserves_firstOne (rootSiblingChild g.parent g.child)
              (readSlot (secondHoleConfig g.parent g.child))
              (some grandchild) g.hhole
              (rootSiblingChild_root g.parent g.child g.hparent))
            (allStatesSupport (secondGrandchild g.parent g.child grandchild))
            (weightedTNFNoAssignedHalt_refine (rootSiblingChild g.parent g.child)
              (readSlot (secondHoleConfig g.parent g.child)) grandchild
              (rootSiblingChild_nohalt g.parent g.child))
            (secondClosed_sound g.parent g.child grandchild hclosed))
      else
        RootedFrontier.residual
          (RawRootPath.step (mv := grandchild)
            (rootSiblingChildPath g.parent g.child g.hparent) g.hrun g.hhole))

def secondCanonicalReplacement (g : SecondHoleGraft) : List Entry :=
  (residuals (secondFrontier g)).filter
    (fun e => canonicalAddress (secondCut g) e.1)

theorem secondCanonicalLocalSound (g : SecondHoleGraft) :
    ∀ m, compatible (rootSiblingChild g.parent g.child) m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ secondCanonicalReplacement g, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases quotientFrontier_sound (secondFrontier g) (secondCut g) (by omega)
      (rootSiblingChild_support g) m (compatible_quotient hm) with hb | ⟨address, q, hopen, hcan, hq⟩
  · exact Or.inl hb
  · exact Or.inr ⟨(address, q),
      List.mem_filter.mpr ⟨OpenLeaf.mem_residuals hopen, hcan⟩, hq⟩

def secondCanonicalGraftAll : List SecondHoleGraft → List Entry → List Entry
  | [], roster => roster
  | g :: rest, roster =>
      secondCanonicalGraftAll rest
        (graftRoster (rootSiblingChild g.parent g.child)
          (secondCanonicalReplacement g) roster)

noncomputable def secondCanonicalRoster : List Entry :=
  secondCanonicalGraftAll secondHoleGrafts canonicalRoster

theorem secondCanonicalGraftAllSound (grafts : List SecondHoleGraft)
    {roster : List Entry}
    (hroot : ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ secondCanonicalGraftAll grafts roster, TNFQuotientCompatible e.2 m := by
  induction grafts generalizing roster with
  | nil =>
      simpa [secondCanonicalGraftAll] using hroot
  | cons g rest ih =>
      have htail := graftRoster_quotient_sound
        (rootSiblingChild_root g.parent g.child g.hparent) hroot
        (secondCanonicalLocalSound g)
      exact ih htail

theorem secondCanonicalRoster_sound :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ secondCanonicalRoster, TNFQuotientCompatible e.2 m := by
  unfold secondCanonicalRoster
  exact secondCanonicalGraftAllSound secondHoleGrafts canonicalRoster_sound

theorem secondCanonicalReplacementCount :
    (secondHoleGrafts.map fun g => (secondCanonicalReplacement g).length).sum = 563 := by
  decide

theorem secondCanonicalRoster_count : secondCanonicalRoster.length = 594 := by
  decide

theorem secondLevelMassDelta :
    61 * 25^9 - 563 * 25^8 = 962 * 25^8 := by
  norm_num

#print axioms secondHoleGrafts_count
#print axioms secondHoleGrafts_pairs
#print axioms secondWitnessesOK
#print axioms secondWitnesses_count
#print axioms secondTwoStateBranchesOK
#print axioms secondTwoStateBranches_count
#print axioms secondCanonicalBranchCount_eq
#print axioms secondClosedCanonicalBranchCount_eq
#print axioms secondNoncanonicalBranchCount_eq
#print axioms secondCanonicalLocalSound
#print axioms secondCanonicalRoster_sound
#print axioms secondCanonicalReplacementCount
#print axioms secondCanonicalRoster_count
#print axioms secondLevelMassDelta

end BB6.Agent47RootSiblingSecondHole

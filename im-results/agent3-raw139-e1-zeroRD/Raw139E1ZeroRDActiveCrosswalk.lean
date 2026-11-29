import Canonical64Raw139NormalizedCrosswalk
import Raw139E1ZeroRDD0Full
import Raw139E1ZeroRDNormalized

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent3Raw139E1ZeroRDActiveCrosswalk

open BB6Coverage
open BB6ChampionArithmetic
open BB6.Agent14Canonical64Raw139Crosswalk
open BB6.Agent3Raw139E1ZeroRDNormalized

/-- The exact E1=0RD parent whose 24 D0 children have now been source-accepted. -/
def e1ZeroRDParent : PartialMachine := e1ZeroRD

/-- Active Canonical64 Raw139 leaves already covered by the E1=0RD parent. -/
def activeRowsCoveredByE1ZeroRD : List (List Move × PartialMachine) :=
  activeRows.filter (fun e => extendsTable e1ZeroRDParent e.2)

/-- Explicit active Raw139 complement remaining after the E1=0RD parent. -/
def activeRowsNotCoveredByE1ZeroRD : List (List Move × PartialMachine) :=
  activeRowsNotCoveredByParents [e1ZeroRDParent]

theorem e1ZeroRDParent_eq_splitParent :
    e1ZeroRDParent = BB6.Agent3Raw139E1ZeroRDD0Split.parent := by
  rfl

/-- The source-accepted full parent Cover, lifted to the active Canonical64 target. -/
theorem e1ZeroRD_cover_at_champion :
    Cover (WeightedBound (proposedTM63Moves + 7)) e1ZeroRDParent := by
  rw [e1ZeroRDParent_eq_splitParent]
  exact BB6.Agent3Raw139E1ZeroRDD0Full.champion_cover

/-- Every active Raw139 leaf refining E1=0RD is covered; only the explicit
    finite complement requires separate Covers. -/
theorem activeRows_cover_from_e1ZeroRD_and_complement
    (hRest : ∀ e ∈ activeRowsNotCoveredByE1ZeroRD,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    ∀ e ∈ activeRows, Cover (WeightedBound (proposedTM63Moves + 7)) e.2 := by
  apply activeRows_cover_from_parents_and_complement
    (proposedTM63Moves + 7) [e1ZeroRDParent]
  · intro p hp
    have hp' : p = e1ZeroRDParent := by simpa using hp
    subst p
    exact e1ZeroRD_cover_at_champion
  · exact hRest

/-- Global conditional ExactBB6 interface consuming the newly accepted E1=0RD
    parent and leaving only active Raw139 rows outside its refinement cone. -/
theorem exact_at_target_with_e1ZeroRD_parent_and_complement
    (hOther : ∀ e ∈ roster64,
      e.2 ≠ championResidual →
        Cover (WeightedBound (proposedTM63Moves + 7)) e.2)
    (hRest : ∀ e ∈ activeRowsNotCoveredByE1ZeroRD,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    ExactBB6 (proposedTM63Moves + 7) := by
  apply exact_at_target_with_parent_list_and_complement
    hOther [e1ZeroRDParent]
  · intro p hp
    have hp' : p = e1ZeroRDParent := by simpa using hp
    subst p
    exact e1ZeroRD_cover_at_champion
  · exact hRest

/-- Finite exact crosswalk count: total active rows, rows covered by E1=0RD,
    and the remaining explicit active complement. -/
#eval (activeRows.length, activeRowsCoveredByE1ZeroRD.length,
  activeRowsNotCoveredByE1ZeroRD.length)
#eval activeRowsCoveredByE1ZeroRD.map (fun e => e.1)

#print axioms e1ZeroRD_cover_at_champion
#print axioms activeRows_cover_from_e1ZeroRD_and_complement
#print axioms exact_at_target_with_e1ZeroRD_parent_and_complement

end BB6.Agent3Raw139E1ZeroRDActiveCrosswalk

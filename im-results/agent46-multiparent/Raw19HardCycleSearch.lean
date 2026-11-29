import Raw19_21_134

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent46MultiParent
open BB6Coverage

/-
A bounded discriminator for the two explicitly identified hard Raw19 children.
We search simple translated zipper-cycle certificates, not arbitrary machine
completions: entry < 33, period 1..16, right/left, and boundary in [-16,16].
Any reported witness is subsequently promoted only through CycleWitness.never
and an original-source Lean axiom audit.
-/

def boundedCycleCandidates (mv : Move) : List CycleWitness :=
  (List.range 33).flatMap fun entry =>
    (List.range 16).flatMap fun periodIndex =>
      [false, true].flatMap fun right =>
        (List.range 33).map fun boundaryCode =>
          { move := mv
            entry := entry
            period := periodIndex + 1
            right := right
            boundary := Int.ofNat boundaryCode - 16 }

def raw19ZeroLAHits : List CycleWitness :=
  (boundedCycleCandidates ⟨false, false, 0⟩).filter
    (CycleWitness.valid raw19 (2,true))

def raw19ZeroLBHits : List CycleWitness :=
  (boundedCycleCandidates ⟨false, false, 1⟩).filter
    (CycleWitness.valid raw19 (2,true))

#eval raw19ZeroLAHits.map fun x => (x.entry, x.period, x.right, x.boundary)
#eval raw19ZeroLBHits.map fun x => (x.entry, x.period, x.right, x.boundary)

end BB6.Agent46MultiParent

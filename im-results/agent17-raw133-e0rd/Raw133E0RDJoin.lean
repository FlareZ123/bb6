import Raw133Base
import Raw131Adapter

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17Raw133E0RDJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- Exact E0=0RD seven-hole child of Raw133. Its first hole is D1. -/
def parent : PartialMachine := BB6.Agent1Raw133.child ⟨false,true,3⟩
def d1Child (mv : Move) : PartialMachine := refine parent (3,true) (some mv)

/-- Exact 24-branch cut from accepted Raw133Kid09, run 46274832859.
    The fifteen cycle certificates close independently of the later holes. -/
def cut : Cut := .split 5 (3,true) (byCutMove [
.closed (.cycle 0 6 true (0)),
.closed (.cycle 1 5 true (1)),
.closed (.cycle 2 4 true (2)),
.unresolved,
.closed (.cycle 3 4 false (3)),
.unresolved,
.closed (.cycle 0 6 true (0)),
.closed (.cycle 1 5 true (1)),
.closed (.cycle 2 4 true (2)),
.closed (.cycle 4 3 true (2)),
.closed (.cycle 4 4 true (2)),
.unresolved,
.unresolved,
.unresolved,
.closed (.cycle 5 2 false (3)),
.unresolved,
.closed (.cycle 4 2 true (2)),
.unresolved,
.closed (.cycle 0 6 true (0)),
.closed (.cycle 1 5 true (1)),
.closed (.cycle 2 4 true (2)),
.unresolved,
.closed (.cycle 4 4 true (2)),
.unresolved
])

theorem checked : check 1000 parent 5 cut = true := by decide

def remainingMoves : List Move := [⟨true,false,0⟩, ⟨true,false,1⟩,
  ⟨false,false,3⟩, ⟨true,false,3⟩, ⟨true,true,3⟩,
  ⟨false,false,5⟩, ⟨false,true,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem exact_frontier : residuals parent 5 cut =
    remainingMoves.map (fun mv => ([mv],d1Child mv)) := by rfl
theorem frontier_mass : openMass 7 5 cut = 2197265625 := by decide

/-- Uniform-bound join for all nine genuine remaining D1 children. -/
theorem cover_from_remaining {T : Nat} (hT : 1000 ≤ T)
    (hrest : ∀ mv ∈ remainingMoves, Cover (WeightedBound T) (d1Child mv)) :
    Cover (WeightedBound T) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T parent 5 cut hT (by decide)
    (BB6.Agent1Raw133.child_support ⟨false,true,3⟩)
    (BB6.Agent1Raw133.child_root ⟨false,true,3⟩)
    (BB6.Agent1Raw133.child_nohalt ⟨false,true,3⟩) checked _ m
    (BB6.Agent1Raw133.compatible_quotient_of_compatible parent m hm)
  intro e he m' hm'
  rw [exact_frontier] at he
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
  exact (hrest mv hmv).sound m' hm'

/-- Combine a 1000-bound child with any larger uniform threshold. -/
theorem cover_mono {B T : Nat} {p : PartialMachine} (hBT : B ≤ T)
    (h : Cover (WeightedBound B) p) : Cover (WeightedBound T) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (h.sound m hm k d hk hd) hBT

/-- Named interface: precisely the nine unclosed six-hole subparents. -/
theorem cover_from_nine {T : Nat} (hT : 1000 ≤ T)
    (h0LD : Cover (WeightedBound T) (d1Child ⟨false,false,3⟩))
    (h0LF : Cover (WeightedBound T) (d1Child ⟨false,false,5⟩))
    (h0RF : Cover (WeightedBound T) (d1Child ⟨false,true,5⟩))
    (h1LA : Cover (WeightedBound T) (d1Child ⟨true,false,0⟩))
    (h1LB : Cover (WeightedBound T) (d1Child ⟨true,false,1⟩))
    (h1LD : Cover (WeightedBound T) (d1Child ⟨true,false,3⟩))
    (h1LF : Cover (WeightedBound T) (d1Child ⟨true,false,5⟩))
    (h1RD : Cover (WeightedBound T) (d1Child ⟨true,true,3⟩))
    (h1RF : Cover (WeightedBound T) (d1Child ⟨true,true,5⟩)) :
    Cover (WeightedBound T) parent := by
  apply cover_from_remaining hT
  intro mv hmv
  simp only [remainingMoves, List.mem_cons, List.not_mem_nil, or_false] at hmv
  rcases hmv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1LA
  · exact h1LB
  · exact h0LD
  · exact h1LD
  · exact h1RD
  · exact h0LF
  · exact h0RF
  · exact h1LF
  · exact h1RF

#print axioms exact_frontier
#print axioms cover_from_remaining
#print axioms cover_mono
#print axioms cover_from_nine
end BB6.Agent17Raw133E0RDJoin

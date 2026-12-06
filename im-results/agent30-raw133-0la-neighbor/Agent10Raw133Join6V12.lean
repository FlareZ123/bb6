import Agent10Raw133Join6V11
import Agent10Raw133F22V2

namespace BB6.Agent10Raw133Join6V12
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def coarse : List PartialMachine :=
  [Agent10Raw133Join6V11.child ⟨false,false,3⟩,
   Agent10Raw133Join6V11.child ⟨false,true,3⟩,
   Agent10Raw133Join6V11.child ⟨true,false,2⟩,
   Agent10Raw133Join6V11.child ⟨true,false,3⟩,
   Agent10Raw133Join6V11.child ⟨true,false,4⟩,
   Agent10Raw133Join6V11.child ⟨true,false,5⟩,
   Agent10Raw133Join6V11.child ⟨true,true,2⟩]

def fine : List PartialMachine := Agent10Raw133F22V2.outstanding

theorem f22_identity : Agent10Raw133Join6V11.child ⟨true,true,4⟩ = Agent10Raw133F22.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem split_exact : Agent10Raw133Join6V11.targetTables = coarse ++ [Agent10Raw133F22.parent] := by
  rw [← f22_identity]
  rfl

theorem bound_mono (p : PartialMachine) (a b : Nat) (hab : a ≤ b)
    (h : Cover (WeightedBound a) p) : Cover (WeightedBound b) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (h.sound m hm k d hk hd) hab

theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t)
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent := by
  apply Agent10Raw133Join6V11.six_hole_cover_of_remaining
  intro t ht
  rw [split_exact] at ht
  rcases List.mem_append.mp ht with h | h
  · exact hc t h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    subst t
    exact bound_mono _ _ _ (by decide +kernel) (Agent10Raw133F22V2.cover_of_remaining hf)

def slots : List (Fin 6 × Bool) :=
  (List.finRange 6).flatMap (fun q => [(q,false),(q,true)])

-- Calculate on exact literal rows, not a discovery statistic.
def holeCount (p : PartialMachine) : Nat :=
  (slots.filter (fun s => (p s).isNone)).length

def cylinderMass (ps : List PartialMachine) : Nat :=
  (ps.map (fun p => 25^(holeCount p))).sum

theorem coarse_count : coarse.length = 7 := by decide +kernel
theorem fine_count : fine.length = 9 := by decide +kernel
theorem coarse_holes : coarse.all (fun p => holeCount p == 5) = true := by decide +kernel
theorem fine_holes : fine.all (fun p => holeCount p == 1) = true := by decide +kernel
theorem cylinder_mass_sum : cylinderMass coarse + cylinderMass fine = 68359600 := by decide +kernel

#print axioms f22_identity
#print axioms split_exact
#print axioms bound_mono
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms fine_count
#print axioms coarse_holes
#print axioms fine_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V12

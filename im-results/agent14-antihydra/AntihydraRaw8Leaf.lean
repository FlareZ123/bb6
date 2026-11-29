import HardRootLeaves

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent14AntihydraRaw8
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath
open BB6.Agent19HardRoot

/-- The exact six-state Antihydra literal in A0,A1,...,F0,F1 order. -/
def machine : Machine := literal [
  some ⟨true,true,1⟩,  some ⟨true,true,0⟩,
  some ⟨false,false,2⟩, some ⟨true,false,4⟩,
  some ⟨true,false,3⟩, some ⟨true,false,2⟩,
  some ⟨true,false,0⟩,  some ⟨false,false,1⟩,
  some ⟨true,false,5⟩,  some ⟨true,true,4⟩,
  none,                some ⟨false,true,0⟩
]

/-- First ordinary queries after the initial A0@0 query. -/
def schedule : List (Nat × Slot) :=
  [ (1, (1,false)),
    (2, (2,true)),
    (3, (2,false)),
    (4, (3,false)),
    (6, (1,true)),
    (7, (4,true)),
    (11,(4,false)),
    (12,(5,true)),
    (13,(0,true)),
    (19,(3,true)) ]

/-- The authentic first-hole path reaches all eleven ordinary rows by 19;
    the sole unqueried row is F0. -/
theorem first_hole_path : FirstHolePath (forgetHaltRows machine) 6 :=
  checked_from_root _ schedule (by decide)

/-- The exact literal is a completion of the accepted Raw8 parent. -/
theorem parent : compatible p8 machine :=
  (parentCheck_iff _ _).mp (by decide)

/-- Every completion of the sparse Antihydra leaf remains in Raw8. -/
theorem leaf_parent :
    ∀ m, compatible (forgetHaltRows machine) m → compatible p8 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide)) parent

/-- The Raw8 parent is an actual member of the accepted canonical roster. -/
theorem parent_roster_member : (addr8, p8) ∈ roster := p8_mem

/-- Exact necessary and sufficient score condition for the 25-completion
    F0 leaf. The blank-delay surcharge is zero. This is a conditional
    obligation, not a halting or nonhalting verdict. -/
theorem cover_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows machine) ↔
      ∀ k, HaltsAfter machine k → k + 1 ≤ B :=
  cover_iff_of_checks machine (5,false) [0] 0 B
    (by decide) (by decide) (by decide) (by simp)

#print axioms first_hole_path
#print axioms parent
#print axioms leaf_parent
#print axioms parent_roster_member
#print axioms cover_iff

end BB6.Agent14AntihydraRaw8

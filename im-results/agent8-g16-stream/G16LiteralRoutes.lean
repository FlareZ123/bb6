import HardRootParents

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace G16LiteralRoutes
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath BB6.Agent19HardRoot

/- Independently transcribed from the original upstream literal tables.
   Parent addresses come from the pinned canonical-124 receiving manifest. -/
def parent2 : PartialMachine := refine (BB6.Agent19HardRoot.root) (1,false) (some ⟨true,false,0⟩)
def addr2 : List Move := [⟨true,false,0⟩]
theorem parent2_roster : (addr2,parent2) ∈ roster := member_of_check _ _ (by decide +kernel)
#print axioms parent2_roster
def parent8 : PartialMachine := refine (BB6.Agent19HardRoot.root) (1,false) (some ⟨false,false,2⟩)
def addr8 : List Move := [⟨false,false,2⟩]
theorem parent8_roster : (addr8,parent8) ∈ roster := member_of_check _ _ (by decide +kernel)
#print axioms parent8_roster
def parent9 : PartialMachine := refine (BB6.Agent19HardRoot.root) (1,false) (some ⟨false,true,2⟩)
def addr9 : List Move := [⟨false,true,2⟩]
theorem parent9_roster : (addr9,parent9) ∈ roster := member_of_check _ _ (by decide +kernel)
#print axioms parent9_roster
def parent10 : PartialMachine := refine (BB6.Agent19HardRoot.root) (1,false) (some ⟨true,false,2⟩)
def addr10 : List Move := [⟨true,false,2⟩]
theorem parent10_roster : (addr10,parent10) ∈ roster := member_of_check _ _ (by decide +kernel)
#print axioms parent10_roster
def parent140 : PartialMachine := refine (refine (BB6.Agent19HardRoot.root) (1,false) (some ⟨true,true,2⟩)) (2,false) (some ⟨true,true,3⟩)
def addr140 : List Move := [⟨true,true,2⟩,⟨true,true,3⟩]
theorem parent140_roster : (addr140,parent140) ∈ roster := member_of_check _ _ (by decide +kernel)
#print axioms parent140_roster

def original01 : Machine := literal [some ⟨true,true,1⟩,some ⟨true,true,2⟩,some ⟨true,false,2⟩,some ⟨false,false,4⟩,some ⟨true,true,3⟩,some ⟨true,true,2⟩,some ⟨true,false,1⟩,some ⟨false,true,0⟩,none,some ⟨false,false,5⟩,some ⟨true,true,3⟩,some ⟨true,false,5⟩]
def schedule01 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(4,(2,false)),(5,(3,false)),(6,(1,true)),(7,(4,true)),(8,(5,true)),(9,(5,false)),(10,(3,true)),(24,(0,true))]
theorem path01 : FirstHolePath (forgetHaltRows original01) 6 :=
  checked_from_root _ schedule01 (by decide +kernel)
theorem parent01_compatible : compatible parent10 original01 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf01_parent : ∀ m, compatible (forgetHaltRows original01) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent01_compatible
theorem cover01_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original01) ↔
      ∀ k, HaltsAfter original01 k → k+1+0≤B :=
  cover_iff_of_checks original01 (4,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path01
#print axioms leaf01_parent
#print axioms cover01_iff

def original02 : Machine := literal [some ⟨true,true,1⟩,some ⟨true,true,2⟩,some ⟨true,false,0⟩,some ⟨false,false,4⟩,some ⟨true,true,3⟩,some ⟨true,true,2⟩,some ⟨true,false,1⟩,some ⟨false,true,0⟩,none,some ⟨false,false,5⟩,some ⟨true,true,3⟩,some ⟨true,false,5⟩]
def schedule02 : List (Nat × Slot) := [(1,(1,false)),(2,(0,true)),(3,(2,true)),(4,(2,false)),(5,(3,false)),(6,(1,true)),(7,(4,true)),(8,(5,true)),(9,(5,false)),(10,(3,true))]
theorem path02 : FirstHolePath (forgetHaltRows original02) 6 :=
  checked_from_root _ schedule02 (by decide +kernel)
theorem parent02_compatible : compatible parent2 original02 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf02_parent : ∀ m, compatible (forgetHaltRows original02) m → compatible parent2 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent02_compatible
theorem cover02_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original02) ↔
      ∀ k, HaltsAfter original02 k → k+1+0≤B :=
  cover_iff_of_checks original02 (4,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path02
#print axioms leaf02_parent
#print axioms cover02_iff

def original03 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,2⟩,some ⟨true,false,2⟩,some ⟨false,true,4⟩,some ⟨false,false,0⟩,some ⟨true,false,3⟩,some ⟨true,false,0⟩,some ⟨true,false,3⟩,none,some ⟨false,true,5⟩,some ⟨true,false,0⟩,some ⟨true,true,5⟩]
def schedule03 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(3,false)),(5,(1,true)),(6,(4,true)),(7,(5,true)),(8,(5,false)),(9,(0,true)),(10,(2,false)),(14,(3,true))]
theorem path03 : FirstHolePath (forgetHaltRows original03) 6 :=
  checked_from_root _ schedule03 (by decide +kernel)
theorem parent03_compatible : compatible parent10 original03 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf03_parent : ∀ m, compatible (forgetHaltRows original03) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent03_compatible
theorem cover03_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original03) ↔
      ∀ k, HaltsAfter original03 k → k+1+1≤B :=
  cover_iff_of_checks original03 (4,false) [0,1] 1 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path03
#print axioms leaf03_parent
#print axioms cover03_iff

def original04 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,false,2⟩,some ⟨false,true,3⟩,some ⟨true,false,0⟩,some ⟨true,false,2⟩,none,some ⟨false,true,4⟩,some ⟨true,false,0⟩,some ⟨true,true,4⟩,some ⟨false,false,0⟩,some ⟨true,false,2⟩]
def schedule04 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(2,false)),(5,(1,true)),(6,(3,true)),(7,(4,true)),(8,(4,false)),(9,(0,true)),(10,(5,false)),(23,(5,true))]
theorem path04 : FirstHolePath (forgetHaltRows original04) 6 :=
  checked_from_root _ schedule04 (by decide +kernel)
theorem parent04_compatible : compatible parent10 original04 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf04_parent : ∀ m, compatible (forgetHaltRows original04) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent04_compatible
theorem cover04_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original04) ↔
      ∀ k, HaltsAfter original04 k → k+1+1≤B :=
  cover_iff_of_checks original04 (3,false) [0,1] 1 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path04
#print axioms leaf04_parent
#print axioms cover04_iff

def original05 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,false,2⟩,some ⟨false,true,3⟩,some ⟨true,false,0⟩,some ⟨true,false,2⟩,none,some ⟨false,true,4⟩,some ⟨true,false,0⟩,some ⟨true,true,4⟩,some ⟨true,false,1⟩,some ⟨true,false,2⟩]
def schedule05 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(2,false)),(5,(1,true)),(6,(3,true)),(7,(4,true)),(8,(4,false)),(9,(0,true)),(10,(5,false)),(21,(5,true))]
theorem path05 : FirstHolePath (forgetHaltRows original05) 6 :=
  checked_from_root _ schedule05 (by decide +kernel)
theorem parent05_compatible : compatible parent10 original05 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf05_parent : ∀ m, compatible (forgetHaltRows original05) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent05_compatible
theorem cover05_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original05) ↔
      ∀ k, HaltsAfter original05 k → k+1+0≤B :=
  cover_iff_of_checks original05 (3,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path05
#print axioms leaf05_parent
#print axioms cover05_iff

def original06 : Machine := literal [some ⟨true,true,1⟩,some ⟨true,true,2⟩,some ⟨true,true,2⟩,some ⟨false,false,4⟩,some ⟨true,true,3⟩,some ⟨true,true,2⟩,some ⟨true,false,1⟩,some ⟨false,true,0⟩,none,some ⟨false,false,5⟩,some ⟨true,true,3⟩,some ⟨true,false,5⟩]
def schedule06 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(3,(3,false)),(4,(1,true)),(5,(4,true)),(6,(5,true)),(7,(5,false)),(8,(3,true)),(11,(2,true)),(20,(0,true))]
theorem path06 : FirstHolePath (forgetHaltRows original06) 6 :=
  checked_from_root _ schedule06 (by decide +kernel)
theorem parent06_compatible : compatible parent140 original06 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf06_parent : ∀ m, compatible (forgetHaltRows original06) m → compatible parent140 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent06_compatible
theorem cover06_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original06) ↔
      ∀ k, HaltsAfter original06 k → k+1+0≤B :=
  cover_iff_of_checks original06 (4,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path06
#print axioms leaf06_parent
#print axioms cover06_iff

def original07 : Machine := literal [some ⟨true,true,1⟩,some ⟨true,true,0⟩,some ⟨true,false,2⟩,some ⟨false,true,2⟩,some ⟨true,true,4⟩,some ⟨false,false,3⟩,some ⟨false,true,4⟩,some ⟨false,false,5⟩,some ⟨true,true,0⟩,none,some ⟨true,true,1⟩,some ⟨true,false,5⟩]
def schedule07 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(3,false)),(4,(4,false)),(5,(0,true)),(9,(3,true)),(10,(5,true)),(11,(5,false)),(12,(1,true)),(13,(2,false))]
theorem path07 : FirstHolePath (forgetHaltRows original07) 6 :=
  checked_from_root _ schedule07 (by decide +kernel)
theorem parent07_compatible : compatible parent10 original07 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf07_parent : ∀ m, compatible (forgetHaltRows original07) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent07_compatible
theorem cover07_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original07) ↔
      ∀ k, HaltsAfter original07 k → k+1+0≤B :=
  cover_iff_of_checks original07 (4,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path07
#print axioms leaf07_parent
#print axioms cover07_iff

def original08 : Machine := literal [some ⟨true,true,1⟩,none,some ⟨false,true,2⟩,some ⟨true,true,1⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨true,true,0⟩,some ⟨false,false,4⟩,some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨false,true,3⟩,some ⟨true,false,5⟩]
def schedule08 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(4,(2,true)),(5,(3,true)),(6,(4,true)),(7,(5,false)),(8,(3,false)),(10,(1,true)),(17,(5,true)),(21,(4,false))]
theorem path08 : FirstHolePath (forgetHaltRows original08) 6 :=
  checked_from_root _ schedule08 (by decide +kernel)
theorem parent08_compatible : compatible parent9 original08 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf08_parent : ∀ m, compatible (forgetHaltRows original08) m → compatible parent9 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent08_compatible
theorem cover08_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original08) ↔
      ∀ k, HaltsAfter original08 k → k+1+0≤B :=
  cover_iff_of_checks original08 (0,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path08
#print axioms leaf08_parent
#print axioms cover08_iff

def original09 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,4⟩,some ⟨true,true,2⟩,none,some ⟨true,true,3⟩,some ⟨true,true,2⟩,some ⟨true,false,0⟩,some ⟨false,true,0⟩,some ⟨false,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,3⟩,some ⟨true,false,5⟩]
def schedule09 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(3,(3,false)),(4,(0,true)),(5,(4,true)),(6,(5,true)),(7,(5,false)),(8,(3,true)),(11,(2,true)),(21,(4,false))]
theorem path09 : FirstHolePath (forgetHaltRows original09) 6 :=
  checked_from_root _ schedule09 (by decide +kernel)
theorem parent09_compatible : compatible parent140 original09 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf09_parent : ∀ m, compatible (forgetHaltRows original09) m → compatible parent140 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent09_compatible
theorem cover09_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original09) ↔
      ∀ k, HaltsAfter original09 k → k+1+0≤B :=
  cover_iff_of_checks original09 (1,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path09
#print axioms leaf09_parent
#print axioms cover09_iff

def original10 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,4⟩,some ⟨false,true,2⟩,some ⟨true,true,1⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨true,true,5⟩,some ⟨false,false,0⟩,some ⟨false,true,3⟩,some ⟨true,false,4⟩,some ⟨true,false,1⟩,none]
def schedule10 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(4,(2,true)),(5,(3,true)),(6,(0,true)),(7,(4,false)),(8,(3,false)),(9,(5,false)),(10,(1,true)),(19,(4,true))]
theorem path10 : FirstHolePath (forgetHaltRows original10) 6 :=
  checked_from_root _ schedule10 (by decide +kernel)
theorem parent10_compatible : compatible parent9 original10 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf10_parent : ∀ m, compatible (forgetHaltRows original10) m → compatible parent9 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent10_compatible
theorem cover10_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original10) ↔
      ∀ k, HaltsAfter original10 k → k+1+0≤B :=
  cover_iff_of_checks original10 (5,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path10
#print axioms leaf10_parent
#print axioms cover10_iff

def original11 : Machine := literal [some ⟨true,true,1⟩,some ⟨true,false,0⟩,some ⟨true,false,2⟩,some ⟨false,true,2⟩,some ⟨true,true,4⟩,some ⟨false,false,3⟩,some ⟨false,true,4⟩,some ⟨false,false,0⟩,some ⟨true,true,5⟩,none,some ⟨true,true,1⟩,some ⟨true,true,5⟩]
def schedule11 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(3,false)),(4,(4,false)),(5,(5,true)),(6,(5,false)),(9,(3,true)),(10,(0,true)),(12,(1,true)),(13,(2,false))]
theorem path11 : FirstHolePath (forgetHaltRows original11) 6 :=
  checked_from_root _ schedule11 (by decide +kernel)
theorem parent11_compatible : compatible parent10 original11 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf11_parent : ∀ m, compatible (forgetHaltRows original11) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent11_compatible
theorem cover11_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original11) ↔
      ∀ k, HaltsAfter original11 k → k+1+0≤B :=
  cover_iff_of_checks original11 (4,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path11
#print axioms leaf11_parent
#print axioms cover11_iff

def original12 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,4⟩,some ⟨false,true,2⟩,some ⟨true,true,1⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨true,true,5⟩,some ⟨false,false,0⟩,some ⟨false,true,3⟩,some ⟨true,false,4⟩,some ⟨true,true,1⟩,none]
def schedule12 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(4,(2,true)),(5,(3,true)),(6,(0,true)),(7,(4,false)),(8,(3,false)),(9,(5,false)),(10,(1,true)),(17,(4,true))]
theorem path12 : FirstHolePath (forgetHaltRows original12) 6 :=
  checked_from_root _ schedule12 (by decide +kernel)
theorem parent12_compatible : compatible parent9 original12 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf12_parent : ∀ m, compatible (forgetHaltRows original12) m → compatible parent9 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent12_compatible
theorem cover12_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original12) ↔
      ∀ k, HaltsAfter original12 k → k+1+0≤B :=
  cover_iff_of_checks original12 (5,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path12
#print axioms leaf12_parent
#print axioms cover12_iff

def original13 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,4⟩,some ⟨false,true,2⟩,some ⟨true,true,1⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨false,true,5⟩,some ⟨false,false,0⟩,some ⟨false,true,3⟩,some ⟨true,false,4⟩,some ⟨true,false,0⟩,none]
def schedule13 : List (Nat × Slot) := [(1,(1,false)),(2,(2,false)),(4,(2,true)),(5,(3,true)),(6,(0,true)),(7,(4,false)),(8,(3,false)),(9,(5,false)),(11,(1,true)),(19,(4,true))]
theorem path13 : FirstHolePath (forgetHaltRows original13) 6 :=
  checked_from_root _ schedule13 (by decide +kernel)
theorem parent13_compatible : compatible parent9 original13 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf13_parent : ∀ m, compatible (forgetHaltRows original13) m → compatible parent9 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent13_compatible
theorem cover13_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original13) ↔
      ∀ k, HaltsAfter original13 k → k+1+0≤B :=
  cover_iff_of_checks original13 (5,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path13
#print axioms leaf13_parent
#print axioms cover13_iff

def original14 : Machine := literal [some ⟨true,true,1⟩,none,some ⟨false,false,2⟩,some ⟨true,false,1⟩,some ⟨true,true,2⟩,some ⟨true,false,3⟩,some ⟨true,false,0⟩,some ⟨false,true,4⟩,some ⟨true,false,1⟩,some ⟨false,true,5⟩,some ⟨false,false,3⟩,some ⟨true,true,5⟩]
def schedule14 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(3,(3,false)),(5,(1,true)),(8,(2,false)),(11,(3,true)),(12,(4,true)),(13,(5,true)),(15,(5,false)),(17,(4,false))]
theorem path14 : FirstHolePath (forgetHaltRows original14) 6 :=
  checked_from_root _ schedule14 (by decide +kernel)
theorem parent14_compatible : compatible parent8 original14 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf14_parent : ∀ m, compatible (forgetHaltRows original14) m → compatible parent8 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent14_compatible
theorem cover14_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original14) ↔
      ∀ k, HaltsAfter original14 k → k+1+0≤B :=
  cover_iff_of_checks original14 (0,true) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path14
#print axioms leaf14_parent
#print axioms cover14_iff

def original15 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,3⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨false,false,4⟩,some ⟨true,false,0⟩,some ⟨false,true,1⟩,some ⟨true,true,3⟩,none,some ⟨false,false,5⟩,some ⟨true,true,0⟩,some ⟨true,false,5⟩]
def schedule15 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(4,(1,true)),(5,(3,true)),(6,(3,false)),(8,(2,false)),(9,(4,true)),(10,(5,true)),(12,(5,false)),(13,(0,true))]
theorem path15 : FirstHolePath (forgetHaltRows original15) 6 :=
  checked_from_root _ schedule15 (by decide +kernel)
theorem parent15_compatible : compatible parent10 original15 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf15_parent : ∀ m, compatible (forgetHaltRows original15) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent15_compatible
theorem cover15_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original15) ↔
      ∀ k, HaltsAfter original15 k → k+1+0≤B :=
  cover_iff_of_checks original15 (4,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path15
#print axioms leaf15_parent
#print axioms cover15_iff

def original16 : Machine := literal [some ⟨true,true,1⟩,some ⟨false,false,1⟩,some ⟨true,false,2⟩,some ⟨true,true,3⟩,some ⟨false,false,4⟩,some ⟨true,false,0⟩,some ⟨false,true,1⟩,some ⟨true,true,3⟩,none,some ⟨false,false,5⟩,some ⟨true,true,0⟩,some ⟨true,false,5⟩]
def schedule16 : List (Nat × Slot) := [(1,(1,false)),(2,(2,true)),(4,(1,true)),(5,(3,true)),(6,(3,false)),(8,(2,false)),(9,(4,true)),(10,(5,true)),(12,(5,false)),(13,(0,true))]
theorem path16 : FirstHolePath (forgetHaltRows original16) 6 :=
  checked_from_root _ schedule16 (by decide +kernel)
theorem parent16_compatible : compatible parent10 original16 :=
  (parentCheck_iff _ _).mp (by decide +kernel)
theorem leaf16_parent : ∀ m, compatible (forgetHaltRows original16) m → compatible parent10 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide +kernel)) parent16_compatible
theorem cover16_iff (B : Nat) :
    Cover (WeightedBound B) (forgetHaltRows original16) ↔
      ∀ k, HaltsAfter original16 k → k+1+0≤B :=
  cover_iff_of_checks original16 (4,false) [0] 0 B
    (by decide +kernel) (by decide +kernel) (by decide) (by simp)
#print axioms path16
#print axioms leaf16_parent
#print axioms cover16_iff

end G16LiteralRoutes

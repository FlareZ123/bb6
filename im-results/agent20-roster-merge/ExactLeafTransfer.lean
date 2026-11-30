import HardRootLeaves
import MacroForestPart04
import MacroReverseClock

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20ExactLeaf
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent8TNFPath
open BB6.Agent19HardRoot
open BB6.RosterMacro

abbrev machine (s : String) : Machine :=
  BB6.CoverageAdapter.toAgent8Machine (BB6.RosterMerge.literal s)

theorem leaf_iff (B : Nat) (m : Machine) (s : Slot)
    (h : oneHaltCheck m s = true) :
    Cover (WeightedBound B) (forgetHaltRows m) ↔ WeightedBound B m := by
  obtain ⟨hh,ho⟩ := oneHaltCheck_sound m s h
  exact oneHalt_cover_iff B m s hh ho

/-- Source leaf Cover, not an assertion of a known source bound. -/
theorem transfer_leaf (B : Nat) (target source : Machine) (t s : Slot)
    (ht : oneHaltCheck target t = true) (hs : oneHaltCheck source s = true)
    (edge : WeightedBound B source → WeightedBound B target)
    (h : Cover (WeightedBound B) (forgetHaltRows source)) :
    Cover (WeightedBound B) (forgetHaltRows target) :=
  (leaf_iff B target t ht).mpr (edge ((leaf_iff B source s hs).mp h))

def p1Sibling : Machine :=
  literal [some ⟨true,true,1⟩, some ⟨true,true,3⟩,
    some ⟨false,false,2⟩, some ⟨false,false,0⟩,
    some ⟨true,false,0⟩, some ⟨true,false,2⟩,
    some ⟨true,true,0⟩, some ⟨true,false,4⟩,
    some ⟨true,true,5⟩, some ⟨false,false,3⟩, none, some ⟨false,true,4⟩]

def sheep139 : Machine :=
  literal [some ⟨true,true,1⟩, some ⟨true,false,0⟩,
    some ⟨true,true,2⟩, some ⟨false,true,4⟩,
    some ⟨true,false,3⟩, some ⟨false,false,0⟩,
    none, some ⟨true,false,2⟩,
    some ⟨true,false,2⟩, some ⟨true,true,5⟩,
    some ⟨true,true,2⟩, some ⟨true,true,4⟩]

theorem p1_eq : machine G112_0_3.cert.first = P1 := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem p1Sibling_eq : machine G112_0_3.cert.second = p1Sibling := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem sheep_eq : machine G103_1_0.cert.second = Sheep := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

theorem sheep139_eq : machine G103_1_0.cert.first = sheep139 := by
  funext s
  rcases s with ⟨q,b⟩
  revert q b
  decide

def p1Sibling_schedule : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,true)),(3,(2,false)),(5,(1,true)),(6,(0,true)),
   (7,(3,false)),(23,(3,true)),(24,(4,true)),(44,(4,false)),(45,(5,true))]
def sheep139_schedule : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,false)),(3,(3,true)),(4,(2,true)),(8,(0,true)),
   (11,(1,true)),(12,(4,true)),(13,(5,false)),(34,(5,true)),(92,(4,false))]

theorem p1Sibling_path : FirstHolePath (forgetHaltRows p1Sibling) 6 :=
  checked_from_root _ p1Sibling_schedule (by decide)
theorem sheep139_path : FirstHolePath (forgetHaltRows sheep139) 6 :=
  checked_from_root _ sheep139_schedule (by decide)

theorem p1Sibling_parent : compatible p8 p1Sibling :=
  (parentCheck_iff _ _).mp (by decide)
theorem sheep139_parent : compatible p139 sheep139 :=
  (parentCheck_iff _ _).mp (by decide)

theorem p1Sibling_leaf_parent : ∀ m, compatible (forgetHaltRows p1Sibling) m → compatible p8 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide)) p1Sibling_parent
theorem sheep139_leaf_parent : ∀ m, compatible (forgetHaltRows sheep139) m → compatible p139 m :=
  leaf_extends_parent _ _ (ordinaryParentCheck_sound _ (by decide)) sheep139_parent

theorem p1_from_sibling (B : Nat)
    (h : Cover (WeightedBound B) (forgetHaltRows p1Sibling)) :
    Cover (WeightedBound B) (forgetHaltRows P1) := by
  apply transfer_leaf B P1 p1Sibling (5,false) (5,false) (by decide) (by decide) _ h
  intro hb
  rw [← p1_eq]
  apply G112_0_3.WeightedTransfer B
  rwa [p1Sibling_eq]

theorem sheep139_from_sheep (B : Nat)
    (h : Cover (WeightedBound B) (forgetHaltRows Sheep)) :
    Cover (WeightedBound B) (forgetHaltRows sheep139) := by
  apply transfer_leaf B sheep139 Sheep (3,false) (5,false) (by decide) (by decide) _ h
  intro hb
  rw [← sheep139_eq]
  apply G103_1_0.WeightedTransfer B
  rwa [sheep_eq]

/-- Both directions at the unweighted decision level, independent of B. -/
theorem machine_halts_iff (c : Certificate) (h : RulesCheck c)
    (d₁ d₂ : Nat) (hr : RootCheck c d₁ d₂) :
    (∃ k, HaltsAfter (machine c.first) k) ↔
    (∃ k, HaltsAfter (machine c.second) k) := by
  have hh := certificate_halts_iff c h d₁ d₂ hr
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := hh.mp ⟨k+1,
      (BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.first) k).mpr hk⟩
    cases n with
    | zero => simp [BB6.Coverage.HaltsAt, BB6.Coverage.run] at hn
    | succ n =>
      exact ⟨n,(BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.second) n).mp hn⟩
  · rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := hh.mpr ⟨k+1,
      (BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.second) k).mpr hk⟩
    cases n with
    | zero => simp [BB6.Coverage.HaltsAt, BB6.Coverage.run] at hn
    | succ n =>
      exact ⟨n,(BB6.CoverageAdapter.halts_agree (BB6.RosterMerge.literal c.first) n).mp hn⟩

theorem p1_decision_iff :
    (∃ k, HaltsAfter P1 k) ↔ (∃ k, HaltsAfter p1Sibling k) := by
  rw [← p1_eq, ← p1Sibling_eq]
  exact machine_halts_iff _ G112_0_3.rules 0 0 G112_0_3.root

theorem sheep_decision_iff :
    (∃ k, HaltsAfter sheep139 k) ↔ (∃ k, HaltsAfter Sheep k) := by
  rw [← sheep139_eq, ← sheep_eq]
  exact machine_halts_iff _ G103_1_0.rules 0 0 G103_1_0.root

#print axioms p1Sibling_path
#print axioms sheep139_path
#print axioms p1_from_sibling
#print axioms sheep139_from_sheep
#print axioms p1_decision_iff
#print axioms sheep_decision_iff
end BB6.Agent20ExactLeaf

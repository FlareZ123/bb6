import WeightedTNF
set_option autoImplicit false
namespace BB6.Agent8Raw54.FirstHoleNoFAR
open BB6Coverage BB6.Agent13BlankDelay

/-- The completion assigning genuine halt to every undefined slot. -/
def haltFill (p : PartialMachine) : Machine := fun s => (p s).getD none

theorem haltFill_compatible (p : PartialMachine) : compatible p (haltFill p) := by
  intro s t h
  simp [haltFill,h]

/-- A reachable undefined transition is a decisive rejection of every
    universal nonhalting certificate, regardless of its decider family. -/
theorem firstHole_hasHalter (p : PartialMachine) (n : Nat) (c : Config)
    (hr : knownRun p n = some c) (hu : p (readSlot c) = none) :
    ∃ m, compatible p m ∧ HaltsAfter m n := by
  have hm := haltFill_compatible p
  have h := knownRun_sound p (haltFill p) hm n c hr
  refine ⟨haltFill p,hm,?_⟩
  constructor
  · simp [h]
  · exact halting_entry (haltFill p) blank c n h (by simp [haltFill,hu])

theorem noUniversalNeverAtHole (p : PartialMachine) (n : Nat) (c : Config)
    (hr : knownRun p n = some c) (hu : p (readSlot c) = none) :
    ¬ (∀ m, compatible p m → NeverHalts m) := by
  intro h
  obtain ⟨m,hm,hhalt⟩ := firstHole_hasHalter p n c hr hu
  have impossible := h m hm (n+1)
  simp [hhalt.2] at impossible

#print axioms firstHole_hasHalter
#print axioms noUniversalNeverAtHole
end BB6.Agent8Raw54.FirstHoleNoFAR

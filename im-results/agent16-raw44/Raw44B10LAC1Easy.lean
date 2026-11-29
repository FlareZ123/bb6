import ZipThreeHoleAudit
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LAC1Easy
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit BB6.Agent31ThreeHole BB6Coverage.Agent10ZipAudit

def parent : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨true,false,1⟩)
  | _, _ => none

def slot : Slot := (2,true)
def child (t : Transition) : PartialMachine := refine parent slot t

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_hole : parent slot = none := by decide

theorem halt_checked : zipQueryOK 15 parent 9 slot = true := by decide +kernel

theorem halt_bound (m : Machine) (hm : compatible (child none) m) : WeightedBound 15 m := by
  obtain ⟨hread, hhole, hw⟩ := zipQueryOK_sound halt_checked
  cases hr : knownRun parent 9 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = slot := by simpa [hr] using hread
    exact first_hole_weighted_halt 15 parent 9 c parent_root hr
      (by simpa [hs] using hhole)
      (by simpa [hs] using BB6.Agent50TNFPilot.weightOK_sound parent slot 9 15 hw)
      m (by simpa [child,hs] using hm)

theorem never_0LC : ∀ m, compatible (child (some ⟨false,false,2⟩)) m → NeverHalts m :=
  zipCycle_sound _ 13 1 false (-1) (by decide) (by decide +kernel)
theorem cover_0LC (B : Nat) : Cover (WeightedBound B) (child (some ⟨false,false,2⟩)) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never_0LC m hm))
#print axioms cover_0LC

theorem never_0LD : ∀ m, compatible (child (some ⟨false,false,3⟩)) m → NeverHalts m :=
  zipCycle_sound _ 5 5 false (1) (by decide) (by decide +kernel)
theorem cover_0LD (B : Nat) : Cover (WeightedBound B) (child (some ⟨false,false,3⟩)) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never_0LD m hm))
#print axioms cover_0LD

theorem never_0RB : ∀ m, compatible (child (some ⟨false,true,1⟩)) m → NeverHalts m :=
  zipCycle_sound _ 8 11 true (0) (by decide) (by decide +kernel)
theorem cover_0RB (B : Nat) : Cover (WeightedBound B) (child (some ⟨false,true,1⟩)) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never_0RB m hm))
#print axioms cover_0RB

theorem never_1LC : ∀ m, compatible (child (some ⟨true,false,2⟩)) m → NeverHalts m :=
  zipCycle_sound _ 10 5 false (0) (by decide) (by decide +kernel)
theorem cover_1LC (B : Nat) : Cover (WeightedBound B) (child (some ⟨true,false,2⟩)) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never_1LC m hm))
#print axioms cover_1LC

theorem never_1LD : ∀ m, compatible (child (some ⟨true,false,3⟩)) m → NeverHalts m :=
  zipCycle_sound _ 5 5 false (1) (by decide) (by decide +kernel)
theorem cover_1LD (B : Nat) : Cover (WeightedBound B) (child (some ⟨true,false,3⟩)) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never_1LD m hm))
#print axioms cover_1LD
#print axioms halt_bound
end BB6.Agent16Raw44B10LAC1Easy

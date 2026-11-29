import PackedPrefixAudit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1OneRBC1Split
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle

def parent : PartialMachine := fromCodes [7,24,11,24,14,24,24,16,24,7,24,24]
def c1 : Slot := (2,true)
def child (i : Fin 24) : PartialMachine := fromCodes [7,24,11,24,14,i.val,24,16,24,7,24,24]
def code (mv : Move) : Fin 24 := ⟨4*mv.next.val+2*mv.write.toNat+mv.right.toNat, by
  have h := mv.next.isLt
  cases mv.write <;> cases mv.right <;> simp [Bool.toNat] <;> omega⟩

theorem child_refine (mv : Move) : refine parent c1 (some mv) = child (code mv) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q; apply tableOK_sound; decide +kernel

theorem c1_halt_cover : Cover (WeightedBound 12) (refine parent c1 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 12 parent 6 c1 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun parent 6 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = c1 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 12 parent 6 c (by decide +kernel) hr
      (by simpa only [hs] using hu) (by simpa only [hs] using weightOK_sound parent c1 6 12 hw)

theorem cycle1 (B : Nat) : Cover (WeightedBound B) (child 1) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 0 7 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle3 (B : Nat) : Cover (WeightedBound B) (child 3) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 0 7 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle7 (B : Nat) : Cover (WeightedBound B) (child 7) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 1 6 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle11 (B : Nat) : Cover (WeightedBound B) (child 11) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 2 5 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle12 (B : Nat) : Cover (WeightedBound B) (child 12) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 1 8 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle14 (B : Nat) : Cover (WeightedBound B) (child 14) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 3 4 true 0 (by decide) (by decide +kernel) m hm))
theorem cycle16 (B : Nat) : Cover (WeightedBound B) (child 16) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 1 7 true 0 (by decide) (by decide +kernel) m hm))

theorem lift_cover {L B : Nat} {p : PartialMachine} (h : L ≤ B) (c : Cover (WeightedBound L) p) : Cover (WeightedBound B) p :=
  .leaf _ (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)

theorem parent_cover (B : Nat) (hB : 12 ≤ B)
    (kids : ∀ i : Fin 24, Cover (WeightedBound B) (child i)) : Cover (WeightedBound B) parent := by
  apply Cover.branch parent c1 (by decide +kernel)
  intro t _
  cases t with
  | none => exact lift_cover hB c1_halt_cover
  | some mv => rw [child_refine]; exact kids (code mv)

def residual : List (Fin 24) := [0,2,4,5,6,8,9,10,13,15,17,18,19,20,21,22,23]
theorem residual_count : residual.length = 17 := by decide

theorem cover_of_residual (B : Nat) (hB : 12 ≤ B)
    (h : ∀ i ∈ residual, Cover (WeightedBound B) (child i)) : Cover (WeightedBound B) parent := by
  apply parent_cover B hB
  intro i
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by
    have hi := i.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hc with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  all_goals subst i
  · exact h 0 (by decide)
  · exact cycle1 B
  · exact h 2 (by decide)
  · exact cycle3 B
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact cycle7 B
  · exact h 8 (by decide)
  · exact h 9 (by decide)
  · exact h 10 (by decide)
  · exact cycle11 B
  · exact cycle12 B
  · exact h 13 (by decide)
  · exact cycle14 B
  · exact h 15 (by decide)
  · exact cycle16 B
  · exact h 17 (by decide)
  · exact h 18 (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · exact h 22 (by decide)
  · exact h 23 (by decide)

#print axioms c1_halt_cover
#print axioms residual_count
#print axioms cover_of_residual
end BB6.Agent3Raw139E1OneRBC1Split

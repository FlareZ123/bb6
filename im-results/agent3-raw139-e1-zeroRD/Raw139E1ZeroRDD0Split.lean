import PackedPrefixAudit
import Leaf2265TwoBoundTarget

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1ZeroRDD0Split
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle

def parent : PartialMachine := fromCodes [7,24,11,24,14,24,24,16,24,13,24,24]
def d0 : Slot := (3,false)
def child (i : Fin 24) : PartialMachine := fromCodes [7,24,11,24,14,24,i.val,16,24,13,24,24]
def code (mv : Move) : Fin 24 := ⟨4*mv.next.val+2*mv.write.toNat+mv.right.toNat, by
  have h := mv.next.isLt
  cases mv.write <;> cases mv.right <;> simp [Bool.toNat] <;> omega⟩

theorem child_refine (mv : Move) : refine parent d0 (some mv) = child (code mv) := by
  rcases mv with ⟨w,r,q⟩
  cases w <;> cases r
  all_goals
    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hq := q.isLt
      simp only [Fin.ext_iff]
      omega
    rcases h with h|h|h|h|h|h
    all_goals subst q; apply tableOK_sound; decide +kernel

theorem d0_halt_cover : Cover (WeightedBound 11) (refine parent d0 none) := by
  have hq := packedQueryOK_sound (show packedQueryOK 11 parent 5 d0 = true by decide +kernel)
  obtain ⟨hread,hu,hw⟩ := hq
  cases hr : knownRun parent 5 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = d0 := by simpa [hr] using hread
    apply Cover.leaf
    rw [← hs]
    exact first_hole_weighted_halt 11 parent 5 c (by decide +kernel) hr
      (by simpa only [hs] using hu) (by simpa only [hs] using weightOK_sound parent d0 5 11 hw)

theorem cycle8 (B : Nat) : Cover (WeightedBound B) (child 8) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 5 2 false 1 (by decide) (by decide +kernel) m hm))
theorem cycle10 (B : Nat) : Cover (WeightedBound B) (child 10) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 5 2 false 1 (by decide) (by decide +kernel) m hm))
theorem cycle12 (B : Nat) : Cover (WeightedBound B) (child 12) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 5 1 false 1 (by decide) (by decide +kernel) m hm))
theorem cycle14 (B : Nat) : Cover (WeightedBound B) (child 14) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 5 1 false 1 (by decide) (by decide +kernel) m hm))
theorem cycle15 (B : Nat) : Cover (WeightedBound B) (child 15) :=
  .leaf _ (fun m hm => weighted_never B m (cycleH_sound _ 8 1 true 2 (by decide) (by decide +kernel) m hm))

theorem lift_cover {L B : Nat} {p : PartialMachine} (h : L ≤ B) (c : Cover (WeightedBound L) p) : Cover (WeightedBound B) p :=
  .leaf _ (fun m hm k d hk hd => Nat.le_trans (c.sound m hm k d hk hd) h)

theorem parent_cover (B : Nat) (hB : 11 ≤ B)
    (kids : ∀ i : Fin 24, Cover (WeightedBound B) (child i)) : Cover (WeightedBound B) parent := by
  apply Cover.branch parent d0 (by decide +kernel)
  intro t _
  cases t with
  | none => exact lift_cover hB d0_halt_cover
  | some mv => rw [child_refine]; exact kids (code mv)

#print axioms child_refine
#print axioms d0_halt_cover
#print axioms cycle8
#print axioms cycle10
#print axioms cycle12
#print axioms cycle14
#print axioms cycle15
#print axioms parent_cover
end BB6.Agent3Raw139E1ZeroRDD0Split

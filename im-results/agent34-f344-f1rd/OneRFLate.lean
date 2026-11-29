import ZipThreeHoleAudit
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRFLate
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit BB6.Agent31ThreeHole BB6.Agent50TNFPilot

def table (f : Nat) : PartialMachine :=
  FAR.fromCodes [7,9,0,24,14,3,18,2,23,14,f,23]

theorem root (f : Nat) : table f initialSlot = some (some ⟨true,true,1⟩) := rfl

theorem nohalt (f : Nat) : weightedTNFNoAssignedHalt (table f) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold table FAR.fromCodes
  split
  next n h => split <;> simp

theorem halt_at {f n B : Nat} (h : zipQueryOK B (table f) n (1,true) = true) :
    HaltsAfter (weightedTNFDefaultCompletion (table f)) n := by
  obtain ⟨hr, hh, _⟩ := zipQueryOK_sound h
  apply (weightedTNF_halt_iff_firstHole _ (nohalt f) n).2
  cases hk : knownRun (table f) n with
  | none => simp [hk] at hr
  | some c =>
    have hs : readSlot c = (1,true) := by simpa [hk] using hr
    exact ⟨c, rfl, by rw [hs]; exact hh⟩

namespace M1646
theorem checked : zipCheck 13293 (table 3) (.last 13291 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 3) m → WeightedBound 13293 m :=
  (certifiedZip 13293 (table 3) (.last 13291 (1,true)) (root 3) (nohalt 3) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 3)) 13291 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M1646
#print axioms M1646.bound
#print axioms M1646.halt

namespace M2894
theorem checked : zipCheck 14413 (table 5) (.last 14410 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 5) m → WeightedBound 14413 m :=
  (certifiedZip 14413 (table 5) (.last 14410 (1,true)) (root 5) (nohalt 5) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 5)) 14410 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M2894
#print axioms M2894.bound
#print axioms M2894.halt

namespace M4374
theorem checked : zipCheck 14394 (table 7) (.last 14392 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 7) m → WeightedBound 14394 m :=
  (certifiedZip 14394 (table 7) (.last 14392 (1,true)) (root 7) (nohalt 7) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 7)) 14392 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M4374
#print axioms M4374.bound
#print axioms M4374.halt

namespace M4652
theorem checked : zipCheck 14412 (table 8) (.last 14410 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 8) m → WeightedBound 14412 m :=
  (certifiedZip 14412 (table 8) (.last 14410 (1,true)) (root 8) (nohalt 8) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 8)) 14410 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M4652
#print axioms M4652.bound
#print axioms M4652.halt

namespace M5743
theorem checked : zipCheck 14376 (table 9) (.last 14374 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 9) m → WeightedBound 14376 m :=
  (certifiedZip 14376 (table 9) (.last 14374 (1,true)) (root 9) (nohalt 9) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 9)) 14374 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M5743
#print axioms M5743.bound
#print axioms M5743.halt

namespace M6049
theorem checked : zipCheck 14394 (table 10) (.last 14392 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 10) m → WeightedBound 14394 m :=
  (certifiedZip 14394 (table 10) (.last 14392 (1,true)) (root 10) (nohalt 10) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 10)) 14392 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M6049
#print axioms M6049.bound
#print axioms M6049.halt

namespace M9238
theorem checked : zipCheck 13277 (table 15) (.last 13275 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 15) m → WeightedBound 13277 m :=
  (certifiedZip 13277 (table 15) (.last 13275 (1,true)) (root 15) (nohalt 15) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 15)) 13275 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M9238
#print axioms M9238.bound
#print axioms M9238.halt

namespace M10152
theorem checked : zipCheck 14376 (table 18) (.last 14374 (1,true)) = true := by decide +kernel
theorem bound : ∀ m, compatible (table 18) m → WeightedBound 14376 m :=
  (certifiedZip 14376 (table 18) (.last 14374 (1,true)) (root 18) (nohalt 18) checked).sound
theorem halt : HaltsAfter (weightedTNFDefaultCompletion (table 18)) 14374 :=
  by
    apply halt_at
    have h := checked
    simp only [zipCheck, Bool.and_eq_true] at h
    exact h.1
end M10152
#print axioms M10152.bound
#print axioms M10152.halt

/-- The score cap 7014 is false even for a single 1RF cylinder.
    The completion has a two-step incoming zero path F → B → A. -/
theorem sharp_2894 (B : Nat) (h : ∀ m, compatible (table 5) m → WeightedBound B m) :
    14413 ≤ B := by
  let m := weightedTNFDefaultCompletion (table 5)
  have hm : compatible (table 5) m := weightedTNFDefaultCompletion_compatible _
  have hd : 2 ∈ delays (zeroNext m) 0 := by decide +kernel
  exact h m hm 14410 2 M2894.halt hd
#print axioms sharp_2894
end BB6.Agent34F344F1.OneRFLate

import Raw36Cut
import PackedZipper

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent18D104Witness1136
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent10ZipAudit
open BB6Coverage.Agent13PackedZipper

def parent : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,12,16,24,24,24,24]
def leaf : PartialMachine := FAR.fromCodes [7,20,11,5,13,18,12,16,2,22,10,24]
def machine : Machine := fun s => (leaf s).getD none

theorem completion : compatible leaf machine := by
  intro s t h
  simp [machine,h]

theorem parent_compatible : compatible parent machine := by
  intro s t h
  rcases s with ⟨q,b⟩
  have hp : ∀ (q : Fin 6) (b : Bool), (parent (q,b)).isSome = true → parent (q,b) = some (machine (q,b)) := by decide
  have he := hp q b (by simp [h])
  rw [h] at he
  exact (Option.some.inj he).symm

theorem reads_hole : (knownRun leaf 1136).map readSlot = some (5,true) := by
  rw [←zipRead_eq, ←readRunP_eq]
  rfl

theorem halts : HaltsAfter machine 1136 := by
  have hh := reads_hole
  cases h : knownRun leaf 1136 with
  | none => simp [h] at hh
  | some c =>
    have hs : readSlot c = (5,true) := by
      rw [h] at hh
      exact Option.some.inj hh
    apply first_hole_halts leaf 1136 c h
    · rw [hs]; rfl
    · rw [hs]
      exact (compatible_refine_iff leaf machine (5,true) (by rfl) none).2 ⟨completion, rfl⟩

theorem lower : ¬ WeightedBound 1136 machine := by
  intro h
  have hh := h 1136 0 halts (by decide)
  omega

theorem parent_not_1136 : ¬ Cover (WeightedBound 1136) parent := by
  intro h
  exact lower (h.sound machine parent_compatible)

#print axioms halts
#print axioms parent_not_1136
end BB6.Agent18D104Witness1136

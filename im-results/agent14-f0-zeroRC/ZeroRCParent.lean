import ZeroRCExact
import ChampionRemainingCover
import WeightedReadOneHalt

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14F0ZeroRCParent
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6.Agent14F0ZeroRCRecursive

theorem ctr_eq :
    ctr = BB6.Agent6F0.AFirst.childA ⟨false,true,2⟩ ⟨false,true,3⟩ := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have := q.isLt
    omega
  rcases hq with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

/-- Lift the coordinate-free exact run to the original partial-machine
    configuration. No evaluation of the trillion-step run is required. -/
theorem reaches_hole :
    ∃ c, knownRun ctr 1191389403577 = some c ∧ readSlot c = (1,true) := by
  have hx : (zrun ctr 1191389403577 start).map project = some c402 :=
    (run_project ctr 1191389403577 start).trans exact_hole
  have hsome : zrun ctr 1191389403577 start ≠ none := by
    intro hnone
    simp [hnone] at hx
  cases hz : zrun ctr 1191389403577 start with
  | none => exact (hsome hz).elim
  | some z =>
    have hp : project z = c402 := by
      simpa only [hz, Option.map_some, Option.some.injEq] using hx
    have hr := zrun_sound ctr (weightedTNFDefaultCompletion ctr)
      (weightedTNFDefaultCompletion_compatible ctr) 1191389403577 start z hz
    rw [start_embed] at hr
    refine ⟨embed z, ?_, ?_⟩
    · rw [weightedTNFKnownRun_eq_defaultRun]
      exact hr
    · rw [read_embed]
      have hq : z.q = 1 := (congrArg Z0.q hp).trans final_slot.1
      have hb : z.l.headD false = true :=
        (congrArg (fun x : Z0 => x.l.headD false) hp).trans final_slot.2
      rw [hq,hb]

theorem leaf_cover (B : Nat) (hB : 1191389403583 ≤ B) :
    Cover (WeightedBound B) ctr := by
  obtain ⟨c,hr,hs⟩ := reaches_hole
  apply Cover.leaf
  apply last_hole_sound_of_margin B 1191389403577 ctr c (by rfl) hr
  · rw [hs,ctr_eq]
    exact BB6.Agent6F0.AFirst.child_hole_B _ _
  · intro s hne
    rw [ctr_eq]
    exact BB6.Agent6F0.AFirst.child_rest_A _ _ s (by simpa only [hs] using hne)
  · omega

theorem parent_cover (B : Nat) (hB : 1191389403583 ≤ B) :
    Cover (WeightedBound B) (BB6.Agent6F0.parent ⟨false,true,2⟩) := by
  apply BB6.Agent48Remaining.cover_zeroRC_of_RD B (by omega)
  rw [← ctr_eq]
  exact leaf_cover B hB

#print axioms reaches_hole
#print axioms leaf_cover
#print axioms parent_cover
end BB6.Agent14F0ZeroRCParent

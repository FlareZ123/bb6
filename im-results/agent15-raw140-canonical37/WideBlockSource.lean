import WideBlock
import BlockFARBridge
import WeightedTNF

namespace BB6WideBlock
open BB6Coverage BB6.Agent13BlankDelay

def sourceCompletion (p : PartialMachine) : Machine := fun s => (p s).getD none

theorem sourceCompletion_compatible (p : PartialMachine) : compatible p (sourceCompletion p) := by
  intro s t h
  simp [sourceCompletion,h]

theorem knownRun_eq_sourceRun (p : PartialMachine) (n : Nat) :
    knownRun p n = BB6Coverage.run (sourceCompletion p) n blank := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [knownRun,BB6Coverage.run,ih]
    rfl

/-- A finite accelerated trace yields an actual execution of every compatible
completion, with the same state and head-relative tape at its endpoint. -/
theorem transfer_finite (M : BB6BlockFAR.Table) (m : Machine)
    (hm : compatible (BB6BlockFAR.partialTable M) m) (n : Nat) (x : BB6BlockFAR.Prim)
    (h : BB6BlockFAR.run M n BB6BlockFAR.primBlank = some x) :
    ∃ c, BB6Coverage.run m n blank = some c ∧ BB6BlockFAR.Related c x := by
  induction n generalizing x with
  | zero =>
    change some BB6BlockFAR.primBlank = some x at h
    have he := Option.some.inj h
    subst x
    exact ⟨blank,rfl,BB6BlockFAR.related_blank⟩
  | succ n ih =>
    rw [BB6BlockFAR.run_succ_last] at h
    cases hx : BB6BlockFAR.run M n BB6BlockFAR.primBlank with
    | none => simp [hx] at h
    | some y =>
      obtain ⟨c,hc,hrel⟩ := ih y hx
      have hs : BB6BlockFAR.primStep M y = some x := by simpa [hx] using h
      obtain ⟨d,hd,hr⟩ := BB6BlockFAR.related_step M m hm c y x hrel hs
      exact ⟨d,by simp [BB6Coverage.run,hc,hd],hr⟩

theorem transfer_known (M : BB6BlockFAR.Table) (n : Nat) (x : BB6BlockFAR.Prim)
    (h : BB6BlockFAR.run M n BB6BlockFAR.primBlank = some x) :
    ∃ c, knownRun (BB6BlockFAR.partialTable M) n = some c ∧ BB6BlockFAR.Related c x := by
  obtain ⟨c,hc,hr⟩ := transfer_finite M (sourceCompletion (BB6BlockFAR.partialTable M))
    (sourceCompletion_compatible _) n x h
  exact ⟨c,(knownRun_eq_sourceRun _ _).trans hc,hr⟩

/-- Generic finite query transfer: the length is symbolic throughout this
proof, so kernel checking does not replay the primitive run. -/
theorem query_to_last_hole (M : BB6BlockFAR.Table) (B n : Nat) (s : Slot)
    (hquery : ∃ x, BB6BlockFAR.run M n BB6BlockFAR.primBlank = some x ∧
      x.q = s.1 ∧ x.r 0 = s.2 ∧ M x.q (x.r 0) = none)
    (hf : BB6BlockFAR.partialTable M initialSlot = some (some ⟨true,true,1⟩))
    (hrest : ∀ slot, slot ≠ s → ∃ mv, BB6BlockFAR.partialTable M slot = some (some mv))
    (hd : ∀ d ∈ possibleDelays (refine (BB6BlockFAR.partialTable M) s none) 0, d+n+1 ≤ B) :
    ∀ m, compatible (BB6BlockFAR.partialTable M) m → WeightedBound B m := by
  obtain ⟨x,hx,hq,hb,hu⟩ := hquery
  obtain ⟨c,hc,hrel⟩ := transfer_known M n x hx
  have h0 : c.tape c.head = x.r 0 := by simpa using hrel.2.2 0
  have hslot : readSlot c = s := by
    change (c.state,c.tape c.head) = s
    rw [hrel.1,h0,hq,hb]
  apply last_hole_sound B (BB6BlockFAR.partialTable M) n c hf hc
  · rw [hslot]
    change (M s.1 s.2).map _ = none
    rw [← hq,← hb,hu]
    rfl
  · simpa only [hslot] using hrest
  · simpa only [hslot] using hd

#print axioms transfer_finite
#print axioms query_to_last_hole
end BB6WideBlock

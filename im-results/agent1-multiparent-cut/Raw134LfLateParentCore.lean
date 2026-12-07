import Raw134LfLatePrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw134LfLate
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent1Raw134LdLate BB6.Agent13BlankDelay

/-- Compose a two-hole late parent without rechecking the long first query.
    In the halt case, only the observed query and the incoming delay bound
    are needed. All other cases are exact ordinary C1 refinements. -/
theorem lateParent_sound (p : PartialMachine) (n B : Nat)
    (hr : run0 p n (project padded) = some terminal)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hslack : n+6 ≤ B)
    (kids : ∀ mv : Move, ∀ m : Machine,
      compatible (refine p (2,true) (some mv)) m → WeightedBound B m)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  cases h : m (2,true) with
  | none =>
    obtain ⟨c,hc,hs⟩ := reached_raw_padded p n terminal hr m hm
    have hs' : readSlot c = (2,true) := hs
    have hn : HaltsAfter m n := by
      constructor
      · simp [hc]
      · rw [run,hc]
        simp only [Option.bind_some,rawStep,hs',h,Option.map_none]
    intro k d hk hd
    have he := halting_time_unique m k n hk hn
    obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal p hf m hm)).mp hd
    have h5 := terminal_delay_le_five hp
    omega
  | some mv =>
    apply kids mv m
    intro s t ht
    by_cases he : s = (2,true)
    · subst s
      simp [refine] at ht
      subst t
      exact h
    · exact hm s t (by simpa [refine,he] using ht)

#print axioms lateParent_sound
end BB6Coverage.Agent1Raw134LfLate

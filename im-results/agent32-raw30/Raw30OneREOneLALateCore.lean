import Raw30OneREOneLAR33
namespace BB6.Agent32Raw30OneREOneLALateCore
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6.Agent32Raw30OneREOneLAR33 (query_of_run totalNever haltAt)
theorem safe_of_query (p : PartialMachine) (hole : Slot) (t : Nat) (z : Z0)
    (hr : run0 p t ⟨0,[],[]⟩ = some z)
    (hs : (z.q,z.l.headD false) = hole)
    (rest : ∀ s : Slot, s ≠ hole → ∃ mv, p s = some (some mv))
    (hB : t+6 ≤ 24000000)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (m : Machine) (hm : compatible p m) : WeightedBound 24000000 m := by
  intro k d hk hd
  obtain ⟨c,hc,hread⟩ := query_of_run p t z hr m hm
  rw [hs] at hread
  cases ht : m hole with
  | none =>
    have hn := haltAt m t c hc (by rw [hread,ht])
    have he := halting_time_unique m k t hk hn
    obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal p hf m hm)).mp hd
    have h5 := terminal_delay_le_five hp
    omega
  | some mv =>
    have hn := totalNever m (by
      intro s
      by_cases he : s=hole
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨v,hv⟩ := rest s he
        exact ⟨v,hm s _ hv⟩)
    have h := hn (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)
#print axioms safe_of_query
end BB6.Agent32Raw30OneREOneLALateCore

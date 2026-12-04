import GapSource
import GapClock
namespace BB6Coverage.Agent46Gap

/-- The final canonical span bounds every actual blank-start halt score,
    with one final query included. No bound on intermediate word sizes,
    number of returns, or gap alphabet is assumed. -/
theorem raw_halt_span_bound (v : Variant) (n : Nat)
    (h : BB6Coverage.HaltsAfter (machine v) n) :
    ∃ j u H c, iterate v j [2,0,2] = .live u H ∧
      canonical v H = .halted c ∧ n=32+u+c ∧
      n+1+480 ≤ 33+clockPotential (span H+2) := by
  obtain ⟨k,t,hn,ht⟩ := (halt_iff v n).1 h
  obtain ⟨j,u,H,c,_,hu,hc,he,hp⟩ :=
    halted_clock_bound v k t [2,0,2] ht
  rw [root_clockPotential] at hp
  exact ⟨j,u,H,c,hu,hc,by omega,by omega⟩

/-- Sufficient weighted-bound obligation: exclude only those authentic
    halting canonical words whose span exceeds the chosen cutoff. -/
theorem bounded_halt_span_score (v : Variant) (B s : Nat)
    (hB : 33+clockPotential (s+2) ≤ B+480)
    (hspan : ∀ j u H c, iterate v j [2,0,2] = .live u H →
      canonical v H = .halted c → span H ≤ s) :
    ∀ n, BB6Coverage.HaltsAfter (machine v) n → n+1 ≤ B := by
  intro n hn
  obtain ⟨j,u,H,c,hu,hc,_,hb⟩ := raw_halt_span_bound v n hn
  have hs := hspan j u H c hu hc
  have hm := clockPotential_mono (r:=span H+2) (s:=s+2) (by omega)
  omega

#print axioms raw_halt_span_bound
#print axioms bounded_halt_span_score
end BB6Coverage.Agent46Gap

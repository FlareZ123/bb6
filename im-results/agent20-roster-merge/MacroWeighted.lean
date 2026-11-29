import MacroCertificate
import RosterWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal Bounded)

theorem certificate_weighted_bound (c : Certificate) (h : RulesCheck c)
    (B d₁ d₂ : Nat) (hroot : RootCheck c d₁ d₂)
    (hmax₁ : ∀ d ∈ delays (zeroNext (toAgent8Machine (literal c.first))) 0, d ≤ d₁)
    (hd₂ : d₂ ∈ delays (zeroNext (toAgent8Machine (literal c.second))) 0)
    (hb : WeightedBound B (toAgent8Machine (literal c.second))) :
    WeightedBound B (toAgent8Machine (literal c.first)) := by
  have hbounded : Bounded c.second B d₂ := by
    intro n hn
    cases n with
    | zero =>
      have hdead := hn.1
      simp [BB6.Coverage.run] at hdead
    | succ k =>
      have hk : HaltsAfter (toAgent8Machine (literal c.second)) k :=
        (halts_agree (literal c.second) k).mp hn
      have hscore := hb k d₂ hk hd₂
      omega
  have htarget := certificate_bound c h B d₁ d₂ hroot hbounded
  intro k d hk hd
  have hhalt : HaltsAt (tick (literal c.first)) (k+1) :=
    (halts_agree (literal c.first) k).mpr hk
  have hscore := htarget (k+1) hhalt
  have hdelay := hmax₁ d hd
  omega

end BB6.RosterMacro

import RosterWitness
import SparseBlankDelay
import CrossCoverage

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6.Coverage
open BB6Coverage

/-- The exact source-level bridge from a rooted merge's halt-attempt clock
    to the weighted blank-delay score. The target delay is bounded above by
    d₁; d₂ is an actual incoming zero-prefix delay of the source. The
    hypothesis a+d₁ ≤ b+d₂ is precisely the condition required by
    valid_bound, with the final halt query counted by halts_agree. -/
theorem valid_weighted_bound (w : Witness) (hv : Valid w)
    (B d₁ d₂ : Nat)
    (hmax₁ : ∀ d ∈ delays (zeroNext (toAgent8Machine (literal w.first))) 0,
      d ≤ d₁)
    (hd₂ : d₂ ∈ delays (zeroNext (toAgent8Machine (literal w.second))) 0)
    (hoff : w.a + d₁ ≤ w.b + d₂)
    (hb : WeightedBound B (toAgent8Machine (literal w.second))) :
    WeightedBound B (toAgent8Machine (literal w.first)) := by
  have hbounded : Bounded w.second B d₂ := by
    intro n hn
    cases n with
    | zero =>
      have hdead := hn.1
      simp [BB6.Coverage.run] at hdead
    | succ k =>
      have hk : HaltsAfter (toAgent8Machine (literal w.second)) k :=
        (halts_agree (literal w.second) k).mp hn
      have hscore := hb k d₂ hk hd₂
      omega
  have htarget := valid_bound w hv B d₁ d₂ hoff hbounded
  intro k d hk hd
  have hhalt : HaltsAt (tick (literal w.first)) (k+1) :=
    (halts_agree (literal w.first) k).mpr hk
  have hscore := htarget (k+1) hhalt
  have hdelay := hmax₁ d hd
  omega

/-- F321's second roster member is the upstream F321 table; the first
    member is its exact 157-vs-128-step rooted merge partner. The finite
    source delay sets are [0,1,2] and [0], respectively. -/
def f321Partner : Machine := toAgent8Machine (literal f321Witness.first)
def f321Machine : Machine := toAgent8Machine (literal f321Witness.second)

theorem f321PartnerDelays :
    delays (zeroNext f321Partner) 0 = [0,1,2] := by
  decide

theorem f321Delays :
    delays (zeroNext f321Machine) 0 = [0] := by
  decide

/-- Any weighted bound for the 157-step-prefix partner transfers to the
    F321 blank-rooted machine. This is conditional transport, not a
    nonhalting verdict for F321. -/
theorem f321WeightedTransfer (B : Nat)
    (h : WeightedBound B f321Partner) :
    WeightedBound B f321Machine := by
  have hv : Valid f321Witness.reverse :=
    reverse_valid f321Witness f321Valid
  apply valid_weighted_bound f321Witness.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext f321Machine) 0 := by
      simpa [f321Machine, f321Witness, Witness.reverse] using hd
    rw [f321Delays] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext f321Partner) 0 := by
      rw [f321PartnerDelays]
      simp
    simpa [f321Partner, f321Witness, Witness.reverse] using hmem
  · change 128 + 0 ≤ 157 + 2
    omega
  · simpa [f321Partner, f321Witness, Witness.reverse] using h

#print axioms valid_weighted_bound
#print axioms f321PartnerDelays
#print axioms f321Delays
#print axioms f321WeightedTransfer

end BB6.RosterMerge

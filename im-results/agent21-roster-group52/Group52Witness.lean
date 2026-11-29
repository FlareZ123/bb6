import RosterWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent21Group52

open BB6.Coverage
open BB6.RosterMerge
open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- The four literal members of community group 52, in the pinned 515-group
    roster order. -/
def member0 : String :=
  "1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF"

def member1 : String :=
  "1RB---_0LC0LB_1LE0RD_1LE0RA_1RF0LD_1RC0RF"

def member2 : String :=
  "1RB0LD_1LC0RD_1LA0LC_1RB0LE_1LF---_0RA0RF"

def member3 : String :=
  "1RB0LE_1LC0RA_1LD0LC_1RB0LA_1LF---_0RD0RF"

/-- Canonical instruction codes for group 52. The merger JSON uses -1 for
    halt and 0..23 for instructions; the Lean encoding uses 0 for halt and
    shifts each instruction by one. -/
def canonical52 : List Nat :=
  [2, 1, 15, 10, 23, 4, 15, 12, 20, 11, 19, 0]

/-- Member 1 reaches the same canonical relative configuration as member 0
    after 4 versus 10 steps. -/
def edge10 : Witness :=
  ⟨member1, member0, canonical52,
    [5, 0, 1, 3, 2, 4], [2, 4, 1, 3, 5, 0],
    false, false, 4, 10⟩

/-- Member 2 reaches member 0's canonical configuration after 0 versus 9
    steps; member 2 has a one-step weighted blank-delay surcharge. -/
def edge20 : Witness :=
  ⟨member2, member0, canonical52,
    [1, 2, 4, 3, 5, 0], [2, 4, 1, 3, 5, 0],
    true, false, 0, 9⟩

/-- Member 3 reaches member 1's canonical configuration after 0 versus 3
    steps. -/
def edge31 : Witness :=
  ⟨member3, member1, canonical52,
    [3, 2, 4, 1, 5, 0], [5, 0, 1, 3, 2, 4],
    true, false, 0, 3⟩

theorem edge10_valid_group52 : Valid edge10 := by decide
theorem edge20_valid_group52 : Valid edge20 := by decide
theorem edge31_valid_group52 : Valid edge31 := by decide

/-- Exact halt-clock alignment for the first edge. -/
theorem edge10_clock_group52 (n : Nat) :
    HaltsAt (tick (literal member1)) (4 + n) ↔
      HaltsAt (tick (literal member0)) (10 + n) :=
  valid_clock edge10 edge10_valid_group52 n

/-- Exact halt-clock alignment for the second edge. -/
theorem edge20_clock_group52 (n : Nat) :
    HaltsAt (tick (literal member2)) n ↔
      HaltsAt (tick (literal member0)) (9 + n) :=
  by simpa [edge20, member2, member0] using (valid_clock edge20 edge20_valid_group52 n)

/-- Exact halt-clock alignment for the third edge. -/
theorem edge31_clock_group52 (n : Nat) :
    HaltsAt (tick (literal member3)) n ↔
      HaltsAt (tick (literal member1)) (3 + n) :=
  by simpa [edge31, member3, member1] using (valid_clock edge31 edge31_valid_group52 n)

/-- Lower-level weighted blank-delay transport for member 1. -/
theorem member1_bound_group52 (B : Nat)
    (h0 : Bounded member0 B 0) : Bounded member1 B 0 :=
  valid_bound edge10 edge10_valid_group52 B 0 0 (by decide) h0

/-- Lower-level weighted blank-delay transport for member 2. -/
theorem member2_bound_group52 (B : Nat)
    (h0 : Bounded member0 B 0) : Bounded member2 B 1 :=
  valid_bound edge20 edge20_valid_group52 B 1 0 (by decide) h0

/-- Lower-level weighted blank-delay transport for member 3, composed
    through member 1. -/
theorem member3_bound_group52 (B : Nat)
    (h0 : Bounded member0 B 0) : Bounded member3 B 0 :=
  valid_bound edge31 edge31_valid_group52 B 0 0 (by decide)
    (member1_bound_group52 B h0)

/-- One lower-level bound on member 0 supplies all four bounds. -/
theorem all_bounds_group52 (B : Nat)
    (h0 : Bounded member0 B 0) :
    Bounded member0 B 0 ∧
    Bounded member1 B 0 ∧
    Bounded member2 B 1 ∧
    Bounded member3 B 0 :=
  ⟨h0, member1_bound_group52 B h0, member2_bound_group52 B h0,
    member3_bound_group52 B h0⟩

/-- Member 0's zero-prefix delay is available as the source delay. -/
theorem member0_zero_delay_group52 :
    0 ∈ delays (zeroNext (toAgent8Machine (literal member0))) 0 := by decide

/-- Member 1 has no zero-prefix delay larger than zero. -/
theorem member1_delay_bound_group52 :
    ∀ d ∈ delays (zeroNext (toAgent8Machine (literal member1))) 0, d ≤ 0 := by decide

/-- Member 2 has no zero-prefix delay larger than one. -/
theorem member2_delay_bound_group52 :
    ∀ d ∈ delays (zeroNext (toAgent8Machine (literal member2))) 0, d ≤ 1 := by decide

/-- Member 3 has no zero-prefix delay larger than zero. -/
theorem member3_delay_bound_group52 :
    ∀ d ∈ delays (zeroNext (toAgent8Machine (literal member3))) 0, d ≤ 0 := by decide

/-- Member 1's actual source WeightedBound follows from member 0's. -/
theorem member1_weighted_group52 (B : Nat)
    (h0 : WeightedBound B (toAgent8Machine (literal member0))) :
    WeightedBound B (toAgent8Machine (literal member1)) :=
  valid_weighted_bound edge10 edge10_valid_group52 B 0 0
    member1_delay_bound_group52 member0_zero_delay_group52
    (by decide) h0

/-- Member 2's exact one-step surcharge is retained in the source bound. -/
theorem member2_weighted_group52 (B : Nat)
    (h0 : WeightedBound B (toAgent8Machine (literal member0))) :
    WeightedBound B (toAgent8Machine (literal member2)) :=
  valid_weighted_bound edge20 edge20_valid_group52 B 1 0
    member2_delay_bound_group52 member0_zero_delay_group52
    (by decide) h0

/-- Member 3's source bound is composed through member 1. -/
theorem member3_weighted_group52 (B : Nat)
    (h0 : WeightedBound B (toAgent8Machine (literal member0))) :
    WeightedBound B (toAgent8Machine (literal member3)) :=
  valid_weighted_bound edge31 edge31_valid_group52 B 0 0
    member3_delay_bound_group52
    (by decide : 0 ∈ delays (zeroNext (toAgent8Machine (literal member1))) 0)
    (by decide)
    (member1_weighted_group52 B h0)

/-- One actual source WeightedBound for member 0 supplies the four
    community-literal bounds, with member 2's delay surcharge explicit. -/
theorem all_weighted_bounds_group52 (B : Nat)
    (h0 : WeightedBound B (toAgent8Machine (literal member0))) :
    WeightedBound B (toAgent8Machine (literal member0)) ∧
    WeightedBound B (toAgent8Machine (literal member1)) ∧
    WeightedBound B (toAgent8Machine (literal member2)) ∧
    WeightedBound B (toAgent8Machine (literal member3)) :=
  ⟨h0, member1_weighted_group52 B h0, member2_weighted_group52 B h0,
    member3_weighted_group52 B h0⟩

#print axioms edge10_valid_group52
#print axioms edge20_valid_group52
#print axioms edge31_valid_group52
#print axioms edge10_clock_group52
#print axioms edge20_clock_group52
#print axioms edge31_clock_group52
#print axioms member1_bound_group52
#print axioms member2_bound_group52
#print axioms member3_bound_group52
#print axioms all_bounds_group52
#print axioms member0_zero_delay_group52
#print axioms member1_delay_bound_group52
#print axioms member2_delay_bound_group52
#print axioms member3_delay_bound_group52
#print axioms member1_weighted_group52
#print axioms member2_weighted_group52
#print axioms member3_weighted_group52
#print axioms all_weighted_bounds_group52

end BB6.Agent21Group52

import D1SecondLevelFrontier
import D6C4Parent
import D6C9Parent
set_option maxHeartbeats 0
namespace BB6.Agent6D1ResidualFilter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole

/-- A proof-carrying list subtraction. Exact table equality is checked over all
12 entries, so a cover for any different cylinder can never erase an obligation. -/
def residual (xs closed : List PartialMachine) : List PartialMachine :=
  xs.filter (fun p => !(closed.any (tableOK p)))

theorem restore {B : Nat} (xs closed : List PartialMachine)
    (hc : ∀ p ∈ closed, Cover (WeightedBound B) p)
    (hr : ∀ p ∈ residual xs closed, Cover (WeightedBound B) p) :
    ∀ p ∈ xs, Cover (WeightedBound B) p := by
  intro p hp
  by_cases h : closed.any (tableOK p) = true
  · obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
    rw [tableOK_sound p q he]
    exact hc q hq
  · apply hr p
    exact List.mem_filter.mpr ⟨hp, by simpa using h⟩

theorem mono {A B : Nat} {p : PartialMachine} (h : A ≤ B)
    (hp : Cover (WeightedBound A) p) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm k d hk hd => Nat.le_trans (hp.sound m hm k d hk hd) h)

def c4 : PartialMachine := FAR.fromCodes [7,24,11,24,14,4,6,13,24,24,24,24]
def c9 : PartialMachine := FAR.fromCodes [7,24,11,24,14,9,6,13,24,24,24,24]
def closed : List PartialMachine := [c4,c9]

theorem closedCover (B : Nat) (hB : 3000 ≤ B) : ∀ p ∈ closed, Cover (WeightedBound B) p := by
  intro p hp
  simp [closed] at hp
  rcases hp with rfl | rfl
  · exact mono hB D6C4.cover
  · exact mono hB D6C9.cover

def frontier : List PartialMachine := residual BB6.Agent6D1SecondLevelFrontier.frontier closed

theorem frontier_length : frontier.length = 100 := by decide +kernel

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ p ∈ frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p :=
  BB6.Agent6D1SecondLevelFrontier.cover_of_frontier B (by omega)
    (restore _ closed (closedCover B hB) h)

#print axioms cover_of_frontier
#print axioms frontier_length
end BB6.Agent6D1ResidualFilter

import Raw11Extra29After148
import Agent5Raw11Extra61
import Agent5Raw11Extra66
import Agent5Raw11Extra69
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent39Raw11Extra61Extra66Extra69AfterExtra29

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def parent61 : PartialMachine := BB6.Agent5Raw11Extra61.parent
def parent66 : PartialMachine := BB6.Agent5Raw11Extra66.parent
def parent69 : PartialMachine := BB6.Agent5Raw11Extra69.parent

/-- The accepted 147-entry Raw11 predecessor after Extra29. -/
def prior : List PartialMachine := BB6.Agent44Raw11Extra29After148.remaining

/-- Consume the three distinct source-generated six-hole parents together. -/
def closed : List PartialMachine := [parent61, parent66, parent69]

def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

def parentCodes : List Nat := closed.map tableCode

def containsCode (codes : List Nat) (p : PartialMachine) : Bool :=
  codes.contains (tableCode p)

def remainingByCode : List PartialMachine :=
  prior.filter (fun p => !containsCode parentCodes p)

theorem remaining_eq_code_filter :
    remaining = remainingByCode := by decide +kernel

theorem parentCodes_nodup : parentCodes.Nodup := by decide +kernel

theorem parentCodes_in_prior :
    ∀ c ∈ parentCodes, c ∈ prior.map tableCode := by decide +kernel

theorem parent61_matches_source :
    parent61 = BB6.Agent5Raw11Extra61.parent := rfl

theorem parent66_matches_source :
    parent66 = BB6.Agent5Raw11Extra66.parent := rfl

theorem parent69_matches_source :
    parent69 = BB6.Agent5Raw11Extra69.parent := rfl

theorem parent61_unique_in_prior :
    (prior.filter (fun p => tableCode p == tableCode parent61)).length = 1 := by
  decide +kernel

theorem parent66_unique_in_prior :
    (prior.filter (fun p => tableCode p == tableCode parent66)).length = 1 := by
  decide +kernel

theorem parent69_unique_in_prior :
    (prior.filter (fun p => tableCode p == tableCode parent69)).length = 1 := by
  decide +kernel

theorem remaining_census :
    (prior.length, remaining.length) = (147, 144) := by decide +kernel

theorem parent61_cover_exists :
    ∃ B, Cover (WeightedBound B) parent61 :=
  ⟨_, BB6.Agent5Raw11Extra61.cover⟩

theorem parent66_cover_exists :
    ∃ B, Cover (WeightedBound B) parent66 :=
  ⟨_, BB6.Agent5Raw11Extra66.cover⟩

theorem parent69_cover_exists :
    ∃ B, Cover (WeightedBound B) parent69 :=
  ⟨_, BB6.Agent5Raw11Extra69.cover⟩

/-- Lift all three independently certified parent Covers to one common bound. -/
theorem common_parent_cover :
    ∃ B, 4663 ≤ B ∧
      Cover (WeightedBound B) parent61 ∧
      Cover (WeightedBound B) parent66 ∧
      Cover (WeightedBound B) parent69 := by
  obtain ⟨B61, h61⟩ := parent61_cover_exists
  obtain ⟨B66, h66⟩ := parent66_cover_exists
  obtain ⟨B69, h69⟩ := parent69_cover_exists
  let B := max 4663 (max B61 (max B66 B69))
  have h61B : B61 ≤ B := by
    exact Nat.le_trans (Nat.le_max_left B61 (max B66 B69))
      (Nat.le_max_right 4663 (max B61 (max B66 B69)))
  have h66B : B66 ≤ B := by
    exact Nat.le_trans (Nat.le_max_left B66 B69)
      (Nat.le_trans (Nat.le_max_right B61 (max B66 B69))
        (Nat.le_max_right 4663 (max B61 (max B66 B69))))
  have h69B : B69 ≤ B := by
    exact Nat.le_trans (Nat.le_max_right B66 B69)
      (Nat.le_trans (Nat.le_max_right B61 (max B66 B69))
        (Nat.le_max_right 4663 (max B61 (max B66 B69))))
  exact ⟨B, Nat.le_max_left 4663 (max B61 (max B66 B69)),
    Q0RosterConsume.liftCover h61B h61,
    Q0RosterConsume.liftCover h66B h66,
    Q0RosterConsume.liftCover h69B h69⟩

/-- The 147-entry Raw11 Cover reduces to the exact 144-entry remainder. -/
theorem raw11_cover_from_144 (B : Nat) (hB : 4663 ≤ B)
    (h61 : Cover (WeightedBound B) parent61)
    (h66 : Cover (WeightedBound B) parent66)
    (h69 : Cover (WeightedBound B) parent69)
    (hRemaining :
      ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra29After148.raw11_cover_from_147 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp [closed] at hp
        rcases hp with rfl | rfl | rfl
        · exact h61
        · exact h66
        · exact h69)
      hRemaining)

/-- A common explicit finite bound exists for the three-parent reduction. -/
theorem raw11_cover_exists :
    ∃ B,
      (∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) →
      Cover (WeightedBound B) BB6.Agent47Raw11Route.parent := by
  obtain ⟨B, hB, h61, h66, h69⟩ := common_parent_cover
  exact ⟨B, fun hRemaining =>
    raw11_cover_from_144 B hB h61 h66 h69 hRemaining⟩

#check BB6.Agent5Raw11Extra61.cover
#check BB6.Agent5Raw11Extra66.cover
#check BB6.Agent5Raw11Extra69.cover
#eval tableCode parent61
#eval tableCode parent66
#eval tableCode parent69

#print axioms BB6.Agent5Raw11Extra61.cover
#print axioms BB6.Agent5Raw11Extra66.cover
#print axioms BB6.Agent5Raw11Extra69.cover
#print axioms remaining_eq_code_filter
#print axioms parentCodes_nodup
#print axioms parentCodes_in_prior
#print axioms parent61_unique_in_prior
#print axioms parent66_unique_in_prior
#print axioms parent69_unique_in_prior
#print axioms remaining_census
#print axioms common_parent_cover
#print axioms raw11_cover_from_144
#print axioms raw11_cover_exists

end BB6.Agent39Raw11Extra61Extra66Extra69AfterExtra29

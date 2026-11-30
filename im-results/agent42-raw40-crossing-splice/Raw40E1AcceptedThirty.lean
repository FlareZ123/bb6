import Raw40E1Eighteen
import Agent42Raw40E1Shard01
import Agent42Raw40E1Shard02
import Agent42Raw40E1Shard03
import Agent42Raw40E1Shard05
import Agent42Raw40E1Shard06
import Agent42Raw40E1Shard12
import Agent42Raw40E1Shard13
import Raw40E1ThirtyNineCount

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1AcceptedThirty
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount BB6.Agent42Raw40E1TwentyCount
open BB6.Agent42Raw40E1ShardCore

/-- The 18-child closure and seven independently source-accepted shard rosters.
    Membership is by the original literal partial table. -/
def roster : List PartialMachine :=
  closed ++
  BB6.Agent42Raw40E1Shard01.roster ++
  BB6.Agent42Raw40E1Shard02.roster ++
  BB6.Agent42Raw40E1Shard03.roster ++
  BB6.Agent42Raw40E1Shard05.roster ++
  BB6.Agent42Raw40E1Shard06.roster ++
  BB6.Agent42Raw40E1Shard12.roster ++
  BB6.Agent42Raw40E1Shard13.roster

theorem roster_count : roster.length = 30 := by decide

theorem all_quotient : ∀ p ∈ roster, ∀ m, TNFQuotientCompatible p m → WeightedBound 9373 m := by
  intro p hp m hm
  simp only [roster, List.mem_append] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · exact BB6.Agent42Raw40E1Eighteen.all_quotient p hp m hm
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard01.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard02.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard03.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard05.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard06.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard12.all_quotient p hp m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Shard13.all_quotient p hp m hm n d hn hd) (by decide)

def remaining : List (List Move × PartialMachine) :=
  pruneWith roster BB6.Agent19Raw40.canonicalRemaining

def remainingE1 : List (List Move × PartialMachine) :=
  remaining.filter fun e => BB6.Agent42Raw40E1ThirtyNineCount.e1Family e.2

/-- The only E1 cylinders not yet in the accepted roster. -/
def pending : List PartialMachine := [
  child ⟨false,false,5⟩,
  child1 ⟨false,false,1⟩,
  child1 ⟨false,false,3⟩,
  child1 ⟨false,false,4⟩,
  child1 ⟨false,false,5⟩,
  child1 ⟨false,true,1⟩,
  child1 ⟨false,true,3⟩,
  child1 ⟨false,true,4⟩,
  child1 ⟨false,true,5⟩]

theorem count : remaining.length = 159 := by decide
theorem e1_count : remainingE1.length = 9 := by decide

/-- Two-way Boolean table census, with exact finite equality rather than hashes. -/
theorem pending_forward :
    remainingE1.all (fun e => pending.any (equalTable e.2)) = true := by decide
theorem pending_reverse :
    pending.all (fun p => remainingE1.any (fun e => equalTable e.2 p)) = true := by decide

theorem prune_sound (B : Nat) (hB : 9373 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ pruneWith roster frontier, TNFQuotientCompatible e.2 m :=
  BB6.Agent42Raw40E1ShardCore.prune_sound roster 9373 B hB all_quotient frontier m h

theorem local_refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 9373 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  apply prune_sound 9373 (by decide) BB6.Agent19Raw40.canonicalRemaining m
  rcases BB6.Agent19Raw40.canonical_local_sound m hm with h | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (h n d hn hd) (by decide))
  · exact Or.inr h

#print axioms roster_count
#print axioms all_quotient
#print axioms count
#print axioms e1_count
#print axioms pending_forward
#print axioms pending_reverse
#print axioms prune_sound
#print axioms local_refined
end BB6.Agent42Raw40E1AcceptedThirty

import Raw40E1ShardCore
import Raw40A1REE10LBAll
import Raw40A1REE10RBAll
import Raw40A1REE10RDAll

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1Shard04
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount BB6.Agent42Raw40E1TwentyCount
open BB6.Agent42Raw40E1ShardCore

def roster : List PartialMachine := [child1 ⟨false,false,1⟩, child1 ⟨false,true,1⟩, child1 ⟨false,true,3⟩]

theorem roster_eq : roster = [BB6.Agent19Raw40.Raw40A1REE10LB.p, BB6.Agent19Raw40.Raw40A1REE10RB.p, BB6.Agent19Raw40.Raw40A1REE10RD.p] := by
  have h0 : child1 ⟨false,false,1⟩ = BB6.Agent19Raw40.Raw40A1REE10LB.p :=
    equalTable_sound _ _ (by decide)
  have h1 : child1 ⟨false,true,1⟩ = BB6.Agent19Raw40.Raw40A1REE10RB.p :=
    equalTable_sound _ _ (by decide)
  have h2 : child1 ⟨false,true,3⟩ = BB6.Agent19Raw40.Raw40A1REE10RD.p :=
    equalTable_sound _ _ (by decide)
  simp only [roster, h0, h1, h2]

theorem all_quotient : ∀ p ∈ roster, ∀ m, TNFQuotientCompatible p m → WeightedBound 2921 m := by
  intro p hp m hm
  rw [roster_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10LB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RB.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent19Raw40.Raw40A1REE10RD.all_quotient m hm n d hn hd) (by decide)

def residual := pruneWith roster BB6.Agent19Raw40.canonicalRemaining
def residualAfter18 := pruneWith roster remaining

theorem count : residual.length = 186 := by decide
theorem count_after18 : residualAfter18.length = 168 := by decide

theorem local_refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ residual, TNFQuotientCompatible e.2 m := by
  apply BB6.Agent42Raw40E1ShardCore.prune_sound roster 2921 7014 (by decide) all_quotient
  rcases BB6.Agent19Raw40.canonical_local_sound m hm with h | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (h n d hn hd) (by decide))
  · exact Or.inr h

#print axioms all_quotient
#print axioms count
#print axioms count_after18
#print axioms local_refined
end BB6.Agent42Raw40E1Shard04

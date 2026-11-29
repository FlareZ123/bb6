import Raw36ParentLive6D101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! A common-threshold composition interface for the three independent
D100, D110 and D112 direct-child proofs. The three Cover premises are
explicit: this theorem does not assert that their source gates have passed.
It also preserves the remaining D104/D116/D122 premises verbatim. -/
namespace BB6.Agent7Raw36Live3
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent29Raw36

def remainingMoves : List Move := [
  ⟨false,false,4⟩, ⟨true,false,4⟩, ⟨true,true,4⟩]

def remainingTables : List PartialMachine := remainingMoves.map d1Child

theorem liftCover {p : PartialMachine} {b B : Nat}
    (h : Cover (WeightedBound b) p) (hb : b ≤ B) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (h.sound m hm k d hk hd) hb

theorem parent_from_three_and_pending
    (B : Nat) (hB : 53257978073992281 ≤ B)
    (h100 : Cover (WeightedBound 53257978073992281)
      (d1Child ⟨false,false,0⟩))
    (h110 : Cover (WeightedBound 5000)
      (d1Child ⟨false,true,4⟩))
    (h112 : Cover (WeightedBound 2600)
      (d1Child ⟨true,false,0⟩))
    (h : ∀ p ∈ remainingTables, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent29Raw36.parent := by
  apply BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14 B (by omega)
  intro p hp
  unfold BB6.Agent18Raw36.parentLiveAfter01_02_14 at hp
  rcases List.mem_map.mp hp with ⟨mv,hm,rfl⟩
  simp only [BB6.Agent18Raw36.d1LiveAfter01_02_14,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact liftCover h100 hB
  · exact liftCover h112 (by omega)
  · exact h _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact liftCover h110 (by omega)
  · exact h _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact h _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)

theorem remaining_count : remainingTables.length = 3 := by decide

#print axioms liftCover
#print axioms parent_from_three_and_pending
#print axioms remaining_count
end BB6.Agent7Raw36Live3

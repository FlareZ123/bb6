import Raw36ParentLive5D112
import Raw36ParentLive5AfterD122

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Compose the accepted D112 live-five interface with the accepted D122
subcylinder. A full D110 parent Cover at B=5000 is an explicit premise;
lifting it to the Canonical37 floor leaves only three direct Raw36 D1
Cover premises: 0LA, 0LE and 1LE.
-/

namespace BB6.Agent29Raw36D112D122
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent29Raw36

def d1LiveAfterD112D122 : List Move := [
  ⟨false,false,0⟩, ⟨false,false,4⟩, ⟨true,false,4⟩]

def parentLiveAfterD112D122 : List PartialMachine :=
  d1LiveAfterD112D122.map d1Child

/-- Lift the D110 parent Cover at 5,000 to the current Canonical37 floor. -/
theorem d110_cover_at_global_floor
    (hD110 : Cover (WeightedBound 5000) (d1Child ⟨false,true,4⟩)) :
    Cover (WeightedBound 6766859) (d1Child ⟨false,true,4⟩) := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (hD110.sound m hm k d hk hd) (by decide)

/-- D112 has already removed D1=1LA from the Raw36 live-six interface.
D122 removes D1=1RE. A D110 parent Cover removes D1=0RE. Only 0LA, 0LE
and 1LE remain as direct Raw36 premises at the Canonical37 floor. -/
theorem parent_cover_from_three_direct_and_full_d110_d122
    (hD110 : Cover (WeightedBound 5000) (d1Child ⟨false,true,4⟩))
    (hD1 : ∀ p ∈ parentLiveAfterD112D122,
      Cover (WeightedBound 6766859) p) :
    Cover (WeightedBound 6766859) BB6.Agent29Raw36.parent := by
  apply BB6.Agent18Raw36.parent_cover_from_live5_at_canonical38_floor
  intro p hp
  unfold BB6.Agent18Raw36.parentLiveAfter01_02_14_except1LA at hp
  rcases List.mem_map.mp hp with ⟨mv,hm,rfl⟩
  simp only [BB6.Agent18Raw36.d1LiveAfter01_02_14_except1LA,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact d110_cover_at_global_floor hD110
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact BB6.Agent29Raw36D122Parent.d122_cover_at 6766859 (by decide)

theorem direct_live_count : parentLiveAfterD112D122.length = 3 := by decide

#print axioms d110_cover_at_global_floor
#print axioms parent_cover_from_three_direct_and_full_d110_d122
#print axioms direct_live_count
end BB6.Agent29Raw36D112D122

import Raw36ParentLive6D101
import Raw36D122SemanticCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Consume the exact D122 (= Raw36 D1=1RE) parent Cover into the accepted
six-live Raw36 parent interface. Five direct D1 Covers remain. This module
is conditional: those five Covers are explicit hypotheses.
-/

namespace BB6.Agent29Raw36D122Parent
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent29Raw36

def d1LiveAfterD122 : List Move := [
  ⟨false,false,0⟩, ⟨true,false,0⟩, ⟨false,false,4⟩,
  ⟨false,true,4⟩, ⟨true,false,4⟩]

def parentLiveAfterD122 : List PartialMachine :=
  d1LiveAfterD122.map d1Child

theorem d122_same_source :
    d1Child ⟨true,true,4⟩ = BB6.Agent7Raw36D122.rootTable := by rfl

theorem d122_cover_at (B : Nat) (hB : 42175 ≤ B) :
    Cover (WeightedBound B) (d1Child ⟨true,true,4⟩) := by
  rw [d122_same_source]
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans
    (BB6.Agent7Raw36D122.cover.sound m hm k d hk hd)
    hB

/-- Once the full D122 parent Cover is source accepted, it discharges the
D1=1RE premise of the Raw36 parent interface. The other five direct D1
children remain explicit assumptions. -/
theorem parent_cover_from_five_direct_and_full_d122
    (B : Nat) (hB : 42175 ≤ B)
    (hD1 : ∀ p ∈ parentLiveAfterD122,
      Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent29Raw36.parent := by
  apply BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14 B (by omega)
  intro p hp
  unfold BB6.Agent18Raw36.parentLiveAfter01_02_14 at hp
  rcases List.mem_map.mp hp with ⟨mv,hm,rfl⟩
  simp only [BB6.Agent18Raw36.d1LiveAfter01_02_14,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact d122_cover_at B hB


def d1LiveAfterD110D122 : List Move := [
  ⟨false,false,0⟩, ⟨true,false,0⟩, ⟨false,false,4⟩,
  ⟨true,false,4⟩]

def parentLiveAfterD110D122 : List PartialMachine :=
  d1LiveAfterD110D122.map d1Child

/-- Consume both closed subcylinders D1=0RE (as an explicit Cover premise)
and D1=1RE (the imported D122 theorem). Four direct D1 Covers remain.
Supplying the independently source-accepted D110 parent Cover therefore
reduces the Raw36 interface from six direct premises to four. -/
theorem parent_cover_from_four_direct_and_full_d110
    (B : Nat) (hB : 42175 ≤ B)
    (hD110 : Cover (WeightedBound B) (d1Child ⟨false,true,4⟩))
    (hD1 : ∀ p ∈ parentLiveAfterD110D122,
      Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent29Raw36.parent := by
  apply BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14 B (by omega)
  intro p hp
  unfold BB6.Agent18Raw36.parentLiveAfter01_02_14 at hp
  rcases List.mem_map.mp hp with ⟨mv,hm,rfl⟩
  simp only [BB6.Agent18Raw36.d1LiveAfter01_02_14,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact hD110
  · exact hD1 _ (List.mem_map.mpr ⟨_,by decide,rfl⟩)
  · exact d122_cover_at B hB

theorem combined_live_count : parentLiveAfterD110D122.length = 4 := by decide

theorem direct_live_count : parentLiveAfterD122.length = 5 := by decide

#print axioms d122_same_source
#print axioms d122_cover_at
#print axioms parent_cover_from_five_direct_and_full_d122
#print axioms parent_cover_from_four_direct_and_full_d110
#print axioms combined_live_count
#print axioms direct_live_count
end BB6.Agent29Raw36D122Parent

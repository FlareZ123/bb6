import Raw36D112Cover
import Raw36ParentLive6D101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Conditional Raw36 parent interface after closing the direct D1=1LA child
(D112). This file does not claim a Raw36 parent Cover: the other five direct
D1 cylinders remain explicit assumptions.
-/

namespace BB6.Agent18Raw36
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent29Raw36 BB6.Agent31ThreeHole

theorem d112_same_source :
    d1Child ⟨true,false,0⟩ = BB6.Agent18.d112parent := by
  exact (tableOK_sound _ _ BB6.Agent18.d112_root_eq).symm

theorem d112_cover_at (B : Nat) (hB : 2600 ≤ B) :
    Cover (WeightedBound B) (d1Child ⟨true,false,0⟩) := by
  rw [d112_same_source]
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans
    (BB6.Agent18.d112_full_cover.sound m hm k d hk hd) hB

def d1LiveAfter01_02_14_except1LA : List Move := [
  ⟨false,false,0⟩,
  ⟨false,false,4⟩, ⟨false,true,4⟩,
  ⟨true,false,4⟩, ⟨true,true,4⟩]

def parentLiveAfter01_02_14_except1LA : List PartialMachine :=
  d1LiveAfter01_02_14_except1LA.map d1Child

theorem parent_cover_from_live5_after_d112 (B : Nat) (hB : 2600 ≤ B)
    (h : ∀ p ∈ parentLiveAfter01_02_14_except1LA,
      Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent29Raw36.parent := by
  apply parent_cover_from_live6_after01_02_14 B (by omega)
  intro p hp
  unfold parentLiveAfter01_02_14 at hp
  rcases List.mem_map.mp hp with ⟨mv,hm,rfl⟩
  simp only [d1LiveAfter01_02_14, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ (List.mem_map.mpr ⟨_, by decide, rfl⟩)
  · exact d112_cover_at B hB
  · exact h _ (List.mem_map.mpr ⟨_, by decide, rfl⟩)
  · exact h _ (List.mem_map.mpr ⟨_, by decide, rfl⟩)
  · exact h _ (List.mem_map.mpr ⟨_, by decide, rfl⟩)
  · exact h _ (List.mem_map.mpr ⟨_, by decide, rfl⟩)

theorem parent_cover_from_live5_at_canonical38_floor
    (h : ∀ p ∈ parentLiveAfter01_02_14_except1LA,
      Cover (WeightedBound 6766859) p) :
    Cover (WeightedBound 6766859) BB6.Agent29Raw36.parent := by
  exact parent_cover_from_live5_after_d112 6766859 (by decide) h

theorem after01_02_14_except1LA_count :
    parentLiveAfter01_02_14_except1LA.length = 5 := by
  decide

#print axioms d112_same_source
#print axioms d112_cover_at
#print axioms parent_cover_from_live5_after_d112
#print axioms parent_cover_from_live5_at_canonical38_floor
#print axioms after01_02_14_except1LA_count
end BB6.Agent18Raw36

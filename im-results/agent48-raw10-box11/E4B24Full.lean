import E4B24Cover
import ExtraFARB24I7
import ExtraFARB24I8
import ExtraFARB24I12
import ExtraFARB24I13
import ExtraFARB24I20
import ExtraFARB24I22
import ExtraFARB24I28
import ExtraFARB24I29
import ExtraFARB24I37
import ExtraFARB24I47

namespace BB6.Agent48E4B24Full
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The receiving roster must coincide with the ten source-proved FAR cylinders. -/
theorem roster_exact : BB6.Agent48E4B24.residualCodes =
    [#[8,2,11,24,17,13,11,18,4,9,20,25],
     #[8,25,11,24,17,13,11,21,4,8,20,14],
     #[8,15,11,24,17,13,11,13,4,22,18,25],
     #[8,11,11,24,17,13,11,13,4,22,18,25],
     #[8,25,11,24,17,13,11,23,4,14,18,12],
     #[8,25,11,24,17,13,11,11,4,14,18,10],
     #[8,25,11,24,17,13,11,23,4,6,18,12],
     #[8,25,11,24,17,13,11,11,4,6,18,10],
     #[8,20,11,24,17,13,11,13,4,18,14,25],
     #[8,20,11,24,17,13,11,19,4,9,2,25]] := by decide +kernel

theorem residual_decided (m : Machine) :
    ResidualH 5807 BB6.Agent48E4B24.residualCodes m := by
  intro ds hd hp
  rw [roster_exact] at hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (BB6.Agent48ExtraFARB24I7.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I8.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I12.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I13.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I20.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I22.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I28.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I29.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I37.never m hp)
  · exact Or.inl (BB6.Agent48ExtraFARB24I47.never m hp)

theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4) (hq : m (1,true) = decode 24) :
    WeightedBound 5812 m :=
  BB6.Agent48E4B24.source_weighted_conditional m hm he hq (residual_decided m)

#print axioms roster_exact
#print axioms residual_decided
#print axioms source_weighted
end BB6.Agent48E4B24Full

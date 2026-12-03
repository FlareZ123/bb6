import E2B20Cover
import E2B20Growth

namespace BB6.Agent48E2B20Reduced
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def residualCodes : List (Array Nat) := [#[8,2,11,20,17,13,11,1,2,21,25,5],
     #[8,4,11,20,17,13,11,1,2,23,25,6],
     #[8,10,11,20,17,13,11,5,2,22,4,25],
     #[8,10,11,20,17,13,11,8,2,22,4,25],
     #[8,10,11,20,17,13,11,13,2,22,4,25],
     #[8,10,11,20,17,13,11,16,2,22,4,25],
     #[8,10,11,20,17,13,11,17,2,22,4,25],
     #[8,21,11,20,17,13,11,13,2,22,20,25]]

-- Match the exact literal receiving roster, not witness indices.
theorem roster_exact : BB6.Agent48E2B20.residualCodes = [#[8,2,11,20,17,13,11,1,2,21,25,5],
     #[8,4,11,20,17,13,11,1,2,23,25,6],
     #[8,10,11,20,17,13,11,5,2,22,4,25],
     #[8,10,11,20,17,13,11,8,2,22,4,25],
     #[8,10,11,20,17,13,11,9,2,22,4,25],
     #[8,10,11,20,17,13,11,13,2,22,4,25],
     #[8,10,11,20,17,13,11,16,2,22,4,25],
     #[8,10,11,20,17,13,11,17,2,22,4,25],
     #[8,21,11,20,17,13,11,13,2,22,20,25]] := by decide +kernel

theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2) (hq : m (1,true) = decode 20)
    (hr : ResidualH 17032 residualCodes m) : WeightedBound 17037 m := by
  apply BB6.Agent48E2B20.source_weighted_conditional m hm he hq
  intro ds hd hp
  rw [roster_exact] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact Or.inl (BB6.Agent48E2B20Growth.D9.never m hp)
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp

#print axioms roster_exact
#print axioms source_weighted
end BB6.Agent48E2B20Reduced

import E2B4Cover
import E2B4Growth

namespace BB6.Agent48E2B4Reduced
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def residualCodes : List (Array Nat) := [#[8,25,11,4,17,13,11,24,2,13,14,18],
     #[8,25,11,4,17,13,11,24,2,5,14,18],
     #[8,16,11,4,17,13,11,22,2,20,12,25],
     #[8,2,11,4,17,13,11,21,2,25,16,24],
     #[8,2,11,4,17,13,11,21,2,25,8,24],
     #[8,2,11,4,17,13,11,21,2,25,16,4],
     #[8,2,11,4,17,13,11,21,2,25,8,4],
     #[8,16,11,4,17,13,11,18,2,22,13,25],
     #[8,16,11,4,17,13,11,18,2,22,5,25]]

-- Match the exact literal receiving roster, not witness indices.
theorem roster_exact : BB6.Agent48E2B4.residualCodes = [#[8,25,11,4,17,13,11,24,2,13,14,18],
     #[8,25,11,4,17,13,11,24,2,5,14,18],
     #[8,16,11,4,17,13,11,22,2,20,12,25],
     #[8,2,11,4,17,13,11,21,2,25,16,24],
     #[8,2,11,4,17,13,11,21,2,25,8,24],
     #[8,2,11,4,17,13,11,21,2,25,16,4],
     #[8,2,11,4,17,13,11,21,2,25,8,4],
     #[8,22,11,4,17,13,11,19,2,1,10,25],
     #[8,16,11,4,17,13,11,18,2,22,13,25],
     #[8,16,11,4,17,13,11,18,2,22,5,25],
     #[8,22,11,4,17,13,11,8,2,14,25,18]] := by decide +kernel

theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2) (hq : m (1,true) = decode 4)
    (hr : ResidualH 3498 residualCodes m) : WeightedBound 3503 m := by
  apply BB6.Agent48E2B4.source_weighted_conditional m hm he hq
  intro ds hd hp
  rw [roster_exact] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact Or.inl (BB6.Agent48E2B4Growth.Row9.never m hp)
  · exact hr _ (by decide +kernel) hp
  · exact hr _ (by decide +kernel) hp
  · exact Or.inl (BB6.Agent48E2B4Growth.Row17.never m hp)

#print axioms roster_exact
#print axioms source_weighted
end BB6.Agent48E2B4Reduced

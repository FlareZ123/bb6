import E2B24Cover
import E2B24Queue

namespace BB6.Agent48E2B24Reduced
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
open BB6.Agent48Box11Conditional
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def residualCodes : List (Array Nat) := []

-- Match the exact literal receiving roster, not witness indices.
theorem roster_exact : BB6.Agent48E2B24.residualCodes = [#[8,25,11,24,17,13,11,3,2,21,6,2],
     #[8,25,11,24,17,13,11,3,2,21,6,10]] := by decide +kernel

theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2) (hq : m (1,true) = decode 24) : WeightedBound 11691 m := by
  apply BB6.Agent48E2B24.source_weighted_conditional m hm he hq
  intro ds hd hp
  rw [roster_exact] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl
  · exact Or.inl (BB6.Agent48E2B24Queue.never2 m hp)
  · exact Or.inl (BB6.Agent48E2B24Queue.never10 m hp)

#print axioms roster_exact
#print axioms source_weighted
end BB6.Agent48E2B24Reduced

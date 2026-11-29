import Box11E2Sweep
import E2B3Cover
import E2B8Cover
import E2B12Cover
import E2B16Cover
import E2B18Cover
import E2B19Cover
import E2B23Cover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11E2HostedCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (code decode code_ok)

def remainingB1 : List Nat := [4,14,15,20,21,22,24]

-- These seven imported branch roots are hosted source-accepted. The three
-- other locally checked large branch roots remain explicit premises until
-- their original source/object closures are available in this consumer.
theorem cut (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (h1 : m (1,true) = decode 1 → WeightedBound 1005 m)
    (h13 : m (1,true) = decode 13 → WeightedBound 1005 m)
    (h17 : m (1,true) = decode 17 → WeightedBound 3005 m)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b → WeightedBound 10005 m) :
    WeightedBound 10005 m := by
  have hb := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hr : m (1,true) ∈ BB6.Agent48Box11.b1Codes.map decode := by
    simpa [BB6.Agent48Box11.baseBox, BB6.Agent48Box11.initial, BB6.Agent49Box6.index, BB6.Agent49Box6.fromCodes] using hb (1,true)
  obtain ⟨b, hb, hq⟩ := List.mem_map.mp hr
  have hc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 8 ∨ b = 10 ∨ b = 12 ∨ b = 13 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 23 ∨ b ∈ remainingB1 := by
    simp only [BB6.Agent48Box11.b1Codes, remainingB1, List.mem_cons, List.mem_nil_iff, or_false] at hb ⊢
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  · intro k d hk hd
    have h := BB6.Agent48Box11E2Sweep.source_b1halt m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h1 hq.symm k d hk hd
    omega
  · exact BB6.Agent48Box11E2Sweep.source_weighted false 10005 m hm he (by simpa using hq.symm)
  · intro k d hk hd
    have h := BB6.Agent48E2B3.source_weighted m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B8.source_weighted m hm he hq.symm k d hk hd
    omega
  · exact BB6.Agent48Box11E2Sweep.source_weighted true 10005 m hm he (by simpa using hq.symm)
  · intro k d hk hd
    have h := BB6.Agent48E2B12.source_weighted m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h13 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B16.source_weighted m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h17 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B18.source_weighted m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B19.source_weighted m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B23.source_weighted m hm he hq.symm k d hk hd
    omega
  · exact hres b hr hq.symm
#print axioms cut
end BB6.Agent48Box11E2HostedCut

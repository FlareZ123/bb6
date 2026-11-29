import E2B3Cover
import E2B8Cover
import E2B12Cover
import E2B15Cover
import E2B17Cover
import E2B21Cover

namespace BB6.Agent48E2NewCut
open BB6Coverage BB6.Agent49BoxBridge BB6.Agent13BlankDelay
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)

def covered : List Nat := [3,8,12,15,17,21]
def residual : List Nat := [0,1,2,4,10,13,14,16,18,19,20,22,23,24]

theorem bounded (b : Nat) (hb : b ∈ covered) (m : Machine)
    (hm : Fits raw10Remainder[11]! m) (he : m (4,false) = decode 2)
    (hq : m (1,true) = decode b) : WeightedBound 5005 m := by
  simp [covered] at hb
  rcases hb with h|h|h|h|h|h <;> subst b
  · intro k d hk hd
    have h := BB6.Agent48E2B3.source_weighted m hm he hq k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B8.source_weighted m hm he hq k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B12.source_weighted m hm he hq k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B15.source_weighted m hm he hq k d hk hd
    omega
  · intro k d hk hd
    have h := BB6.Agent48E2B17.source_weighted m hm he hq k d hk hd
    omega
  · exact BB6.Agent48E2B21.source_weighted m hm he hq

theorem cut (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hrest : ∀ b ∈ residual, m (1,true) = decode b → WeightedBound 5005 m) :
    WeightedBound 5005 m := by
  have hd := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hq := hd (1,true)
  change m (1,true) ∈ BB6.Agent48Box11.b1Codes.map decode at hq
  obtain ⟨b,hb,hbq⟩ := List.mem_map.mp hq
  have hs : b ∈ covered ∨ b ∈ residual := by
    simp [BB6.Agent48Box11.b1Codes,covered,residual] at *
    omega
  rcases hs with h|h
  · exact bounded b h m hm he hbq.symm
  · exact hrest b h hbq.symm

#print axioms bounded
#print axioms cut
end BB6.Agent48E2NewCut

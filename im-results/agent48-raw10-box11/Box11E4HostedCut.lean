import Box11E4Cut
import E4B1Cover
import E4B3Cover
import E4B10Cover
import E4B13Cover
import E4B14Cover
import E4B15Cover
import E4B16Cover
import E4B17Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4HostedCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)

theorem cut (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hres : ∀ b ∈ BB6.Agent48Box11E4Cut.remainingB1,
      m (1,true) = decode b → WeightedBound 4261 m) :
    WeightedBound 4261 m := by
  exact BB6.Agent48Box11E4Cut.cut m hm he
    (fun hq => BB6.Agent48E4B1.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B3.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B10.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B13.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B14.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B15.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B16.source_weighted m hm he hq)
    (fun hq => BB6.Agent48E4B17.source_weighted m hm he hq)
    hres

#print axioms cut
end BB6.Agent48Box11E4HostedCut

import Box27D12AcceptedJoin
import Box27Child12V02Bound
import Box27Orbit12V04Source
import Box27Orbit12V18Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D12CompleteParent
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent13.Box17 (decode)

/-- Hypothesis-free source theorem for the complete D0=12 six-hole cylinder.
    The seven canonical D1 children are discharged by the regenerated 12/2
    source proof, the accepted 12/4 and 12/18 source artifacts, and the accepted
    12/3, 12/17, 12/19 and 12/20 join; the E/F quotient and closed-child bank
    account for every other D1 code. -/
theorem source_bound (m : Machine)
    (hm : Fits raw10Remainder[27]! m)
    (hd : m (3,false) = decode 12) : WeightedBound 1687 m :=
  BB6.Agent49.Box27D12AcceptedJoin.d12_bound
    BB6.Agent49.Box27Child12V02.source_bound
    BB6.Agent49.Box27Orbit12V04.source_bound
    BB6.Agent49.Box27Orbit12V18.source_bound
    m hm hd

#print axioms source_bound
end BB6.Agent49.Box27D12CompleteParent

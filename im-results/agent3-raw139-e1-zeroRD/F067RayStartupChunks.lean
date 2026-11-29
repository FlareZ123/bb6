/- Exact startup reachability assembled from independently compiled chunk modules. -/
import F067RayStartupBase
import F067RayStartupChunk00
import F067RayStartupChunk01
import F067RayStartupChunk02
import F067RayStartupChunk03
import F067RayStartupChunk04
import F067RayStartupChunk05
import F067RayStartupChunk06
import F067RayStartupChunk07
import F067RayStartupChunk08
import F067RayStartupChunk09
import F067RayStartupChunk10
import F067RayStartupChunk11
open BB6BlockFAR
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3F067
theorem phase1_raw_reach : (cfg_F [] [1]) [target_tm]⊢^{7063998873248588}
    (cfg_F (evalRLE expectedPhase1L) [5]) := by
  exact (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk1 startupChunk2) (ReachesIn.trans startupChunk3 startupChunk4)) (ReachesIn.trans (ReachesIn.trans startupChunk5 startupChunk6) (ReachesIn.trans startupChunk7 startupChunk8))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk9 startupChunk10) (ReachesIn.trans startupChunk11 startupChunk12)) (ReachesIn.trans (ReachesIn.trans startupChunk13 startupChunk14) startupChunk15))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk16 startupChunk17) (ReachesIn.trans startupChunk18 startupChunk19)) (ReachesIn.trans (ReachesIn.trans startupChunk20 startupChunk21) (ReachesIn.trans startupChunk22 startupChunk23))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk24 startupChunk25) (ReachesIn.trans startupChunk26 startupChunk27)) (ReachesIn.trans (ReachesIn.trans startupChunk28 startupChunk29) startupChunk30)))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk31 startupChunk32) (ReachesIn.trans startupChunk33 startupChunk34)) (ReachesIn.trans (ReachesIn.trans startupChunk35 startupChunk36) (ReachesIn.trans startupChunk37 startupChunk38))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk39 startupChunk40) (ReachesIn.trans startupChunk41 startupChunk42)) (ReachesIn.trans (ReachesIn.trans startupChunk43 startupChunk44) startupChunk45))) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk46 startupChunk47) (ReachesIn.trans startupChunk48 startupChunk49)) (ReachesIn.trans (ReachesIn.trans startupChunk50 startupChunk51) startupChunk52)) (ReachesIn.trans (ReachesIn.trans (ReachesIn.trans startupChunk53 startupChunk54) (ReachesIn.trans startupChunk55 startupChunk56)) (ReachesIn.trans (ReachesIn.trans startupChunk57 startupChunk58) startupChunk59)))))

#print axioms phase1_raw_reach
end BB6.Agent3F067

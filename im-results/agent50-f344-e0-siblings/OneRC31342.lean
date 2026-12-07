import F1BoundBase
import OneRC313420LA
import OneRC313420LC
import OneRC313420LD
import OneRC313420LE
import OneRC313420LF
import OneRC313420RA
import OneRC313420RB
import OneRC313420RC
import OneRC313420RD
import OneRC313420RE
import OneRC313420RF
import OneRC313421LA
import OneRC313421LC
import OneRC313421LD
import OneRC313421LE
import OneRC313421LF
import OneRC313421RA
import OneRC313421RB
import OneRC313421RC
import OneRC313421RD
import OneRC313421RE
import OneRC313421RF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneRC31342
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot BB6.Agent50F344F1

def codes : List Nat := [7,9,0,24,14,23,18,14,11,19,24,3]
def table : PartialMachine := FAR.fromCodes codes
def cut : Cut := .split 1108 (5,false) (byCutMove [
  .bounded BB6.Agent50OneRC313420LA.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420LA.never m hm)),
  .closed (.last 1109 (1,true)),
  .bounded BB6.Agent50OneRC313420LC.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420LC.never m hm)),
  .bounded BB6.Agent50OneRC313420LD.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420LD.never m hm)),
  .bounded BB6.Agent50OneRC313420LE.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420LE.never m hm)),
  .bounded BB6.Agent50OneRC313420LF.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420LF.never m hm)),
  .bounded BB6.Agent50OneRC313420RA.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RA.never m hm)),
  .bounded BB6.Agent50OneRC313420RB.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RB.never m hm)),
  .bounded BB6.Agent50OneRC313420RC.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RC.never m hm)),
  .bounded BB6.Agent50OneRC313420RD.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RD.never m hm)),
  .bounded BB6.Agent50OneRC313420RE.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RE.never m hm)),
  .bounded BB6.Agent50OneRC313420RF.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313420RF.never m hm)),
  .bounded BB6.Agent50OneRC313421LA.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421LA.never m hm)),
  .closed (.last 1109 (1,true)),
  .bounded BB6.Agent50OneRC313421LC.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421LC.never m hm)),
  .bounded BB6.Agent50OneRC313421LD.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421LD.never m hm)),
  .bounded BB6.Agent50OneRC313421LE.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421LE.never m hm)),
  .bounded BB6.Agent50OneRC313421LF.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421LF.never m hm)),
  .bounded BB6.Agent50OneRC313421RA.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RA.never m hm)),
  .bounded BB6.Agent50OneRC313421RB.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RB.never m hm)),
  .bounded BB6.Agent50OneRC313421RC.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RC.never m hm)),
  .bounded BB6.Agent50OneRC313421RD.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RD.never m hm)),
  .bounded BB6.Agent50OneRC313421RE.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RE.never m hm)),
  .bounded BB6.Agent50OneRC313421RF.table 0 (fun m hm => weighted_never 0 m (BB6.Agent50OneRC313421RF.never m hm))
])
theorem checked : check 14413 table 6 cut = true := by decide
theorem no_residuals : residuals table 6 cut = [] := by decide
theorem closed : ∀ m, compatible table m → WeightedBound 14413 m :=
  close_at 14413 codes cut (by decide) checked no_residuals
#print axioms closed
end BB6.Agent50OneRC31342

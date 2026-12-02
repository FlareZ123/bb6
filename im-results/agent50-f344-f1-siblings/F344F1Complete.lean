import F344ParentBridgeF1Six
import F1BoundBase
import Raw0F344Canonical
import F1ZeroLB
import F1OneLA
import F1OneLB
import F1OneLC
import F1OneLF
import F1ZeroRB
import F1ZeroRC
import F1ZeroRE
import F1OneRC
import F1OneRD
import F1OneRF
import F1OneRA
import F1OneRB

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344F1.Complete

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent45Raw0FARPaths BB6.Agent39F344RootedGraft
open BB6.Agent47RootZero

/-- All 24 ordinary moves of the authenticated F1 hole; the halt alternative
    is handled by the checked first-hole split. The largest child cap is 14413. -/
def f1Cut : Cut := .split 6 (5,true) (byCutMove [
  .bounded (stepAt f344_p4 6 BB6.Agent34F344SideSiblings.f1_0LA) 7014 BB6.Agent34F344SideSiblings.f1_0LA_bound, -- 0LA
  .bounded BB6.Agent50F344F1.ZeroLB.F1ZeroLB.table 7014 BB6.Agent50F344F1.ZeroLB.F1ZeroLB.closed, -- 0LB
  .bounded BB6.Agent50F344F1.ZeroLC.F1ZeroLC.table 7014 BB6.Agent50F344F1.ZeroLC.F1ZeroLC.closed, -- 0LC
  .bounded BB6.Agent50F344F1.ZeroLD.F1ZeroLD.table 7014 BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed, -- 0LD
  .bounded BB6.Agent34F344ParentIntegration.f344_f1le_table 7014 BB6.Agent34F344ParentIntegration.f344_f1le_weighted, -- 0LE
  .bounded BB6.Agent34F344ParentIntegration.f344_f1lf_table 7014 BB6.Agent34F344ParentIntegration.f344_f1lf_weighted, -- 0LF
  .bounded (stepAt f344_p4 6 BB6.Agent34F344SideSiblings.f1_0RA) 7014 BB6.Agent34F344SideSiblings.f1_0RA_bound, -- 0RA
  .bounded BB6.Agent50F344F1.ZeroRB.F1ZeroRB.table 7014 BB6.Agent50F344F1.ZeroRB.F1ZeroRB.closed, -- 0RB
  .bounded BB6.Agent50F344F1.ZeroRC.F1ZeroRC.table 7014 BB6.Agent50F344F1.ZeroRC.F1ZeroRC.closed, -- 0RC
  .bounded BB6.Agent50F344F1.ZeroRD.F1ZeroRD.table 7014 BB6.Agent50F344F1.ZeroRD.F1ZeroRD.closed, -- 0RD
  .bounded BB6.Agent50F344F1.ZeroRE.F1ZeroRE.table 7014 BB6.Agent50F344F1.ZeroRE.F1ZeroRE.closed, -- 0RE
  .bounded f344_p5 7014 BB6.Agent34F344ParentIntegration.f344_p5_weighted, -- 0RF
  .bounded BB6.Agent50F344F1.OneLA.F1OneLA.table 7014 BB6.Agent50F344F1.OneLA.F1OneLA.closed, -- 1LA
  .bounded BB6.Agent50F344F1.OneLB.F1OneLB.table 7014 BB6.Agent50F344F1.OneLB.F1OneLB.closed, -- 1LB
  .bounded BB6.Agent50F344F1.OneLC.F1OneLC.table 7014 BB6.Agent50F344F1.OneLC.F1OneLC.closed, -- 1LC
  .bounded BB6.Agent50F344F1.OneLD.F1OneLD.table 7014 BB6.Agent50F344F1.OneLD.F1OneLD.closed, -- 1LD
  .bounded BB6.Agent50F344F1.F1OneLE.table 7014 BB6.Agent50F344F1.F1OneLE.closed, -- 1LE
  .bounded BB6.Agent50F344F1.OneLF.F1OneLF.table 7014 BB6.Agent50F344F1.OneLF.F1OneLF.closed, -- 1LF
  .bounded BB6.Agent50F344F1.OneRA.F1OneRA.table 7014 BB6.Agent50F344F1.OneRA.F1OneRA.closed, -- 1RA
  .bounded BB6.Agent50F344F1.OneRB.F1OneRB.table 7014 BB6.Agent50F344F1.OneRB.F1OneRB.closed, -- 1RB
  .bounded BB6.Agent50F344F1.OneRC.F1OneRC.table 7014 BB6.Agent50F344F1.OneRC.F1OneRC.closed, -- 1RC
  .bounded BB6.Agent50F344F1.OneRD.F1OneRD.table 7014 BB6.Agent50F344F1.OneRD.F1OneRD.closed, -- 1RD
  .bounded BB6.Agent50F344F1.OneRE.F1OneRE.table 7014 BB6.Agent50F344F1.OneRE.F1OneRE.closed, -- 1RE
  .bounded BB6.Agent50F344F1.OneRF.F1OneRF.table 14413 BB6.Agent50F344F1.OneRF.F1OneRF.closed -- 1RF
])

theorem f1_checked : check 14413 BB6.Agent34F344Canonical.p4 6 f1Cut = true := by
  decide +kernel

theorem f1_no_residuals : residuals BB6.Agent34F344Canonical.p4 6 f1Cut = [] := by
  decide +kernel

theorem f1_complete : BB6.Agent34F344Canonical.F1Bound := by
  intro m hm
  exact BB6.Agent50F344F1.close_at 14413
    [7,9,0,24,14,24,18,24,23,24,24,24] f1Cut
    (by decide) f1_checked f1_no_residuals m hm

/-- The selected six-hole branch is closed, not merely refined further. -/
def raw0Cut : Cut := BB6.Agent34F344Canonical.closedF1Cut f1_complete

theorem raw0_count : (residuals BB6.Agent34F344Canonical.p0 2 raw0Cut).length = 32 :=
  BB6.Agent34F344Canonical.closed_f1_count f1_complete

theorem raw0_sound : ∀ m, compatible BB6.Agent34F344Canonical.p0 m →
    WeightedBound 14413 m ∨
      ∃ e ∈ residuals BB6.Agent34F344Canonical.p0 2 raw0Cut,
        TNFQuotientCompatible e.2 m :=
  BB6.Agent34F344Canonical.closed_f1_sound f1_complete

#print axioms f1_checked
#print axioms f1_no_residuals
#print axioms f1_complete
#print axioms raw0_count
#print axioms raw0_sound
end BB6.Agent50F344F1.Complete

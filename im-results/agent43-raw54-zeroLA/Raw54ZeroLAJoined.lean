import ZeroLAConditional
import ZeroLAPrefix
import Raw54ZeroLAGrowth
import Raw54ZeroLAZeroLACutRoot
import Raw54ZeroLAZeroLBCutRoot
import Raw54ZeroLAZeroLCCutRoot
import Raw54ZeroLAZeroLECutRoot
import Raw54ZeroLAZeroRBCutRoot
import Raw54ZeroLAZeroRFCutRoot
import Raw54ZeroLAOneLACutRoot
import Raw54ZeroLAOneLBCutRoot
import Raw54ZeroLAOneLCCutRoot
import Raw54ZeroLAOneLECutRoot
import Raw54ZeroLAOneRCCutRoot
import Raw54ZeroLAOneRDCutRoot
import Raw54ZeroLAOneRECutRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA.Joined
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

def table : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,14,16,24,0,24,24]
def tree : Cut := .split 11 (4,false) (byCutMove [
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLACutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLACutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLBCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLBCutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLCCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLCCutRoot.bound,
.closed (.cycle 3 14 false 3),
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLECutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLECutRoot.bound,
.unresolved,
.unresolved,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroRBCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroRBCutRoot.bound,
.closed (.proven BB6.Agent43Raw54ZeroLA.p BB6.Agent43Raw54ZeroLA.never),
.closed (.cycle 3 9 false 3),
.closed (.cycle 7 14 true (-1)),
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroRFCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroRFCutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLACutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLACutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLBCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLBCutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLCCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLCCutRoot.bound,
.closed (.cycle 10 7 false 2),
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLECutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneLECutRoot.bound,
.unresolved,
.unresolved,
.unresolved,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRCCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRCCutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRDCutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRDCutRoot.bound,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRECutRoot.table 100000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRECutRoot.bound,
.unresolved])
theorem checked : check 100000 table 6 tree = true :=
  (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem residual_count : (residuals table 6 tree).length = 6 := by decide
theorem open_mass : openMass 6 6 tree = 58593750 := by decide

def remainingMoves : List Move := [⟨false,true,0⟩,⟨true,true,0⟩,⟨true,true,1⟩,⟨false,false,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]
theorem residual_addresses : (residuals table 6 tree).map Prod.fst = remainingMoves.map (fun mv => [mv]) := by decide

theorem root_reduction (m : Machine) (hm : compatible table m) :
    WeightedBound 100000 m ∨ ∃ e ∈ residuals table 6 tree, BB6.Agent13BlankDelay.TNFQuotientCompatible e.2 m :=
  sound 100000 table 6 tree (by decide) (BB6.Agent50TNFPilot.support6 table) (by decide)
    (BB6.Agent43.Raw54ZeroLA.codes_nohalt _) checked m (BB6.Agent47CanonicalFrontier.compatible_quotient hm)

theorem conditional_bound
    (h : ∀ e ∈ residuals table 6 tree, ∀ m, compatible e.2 m → WeightedBound 100000 m)
    (m : Machine) (hm : compatible table m) : WeightedBound 100000 m :=
  BB6.Agent43.Raw54ZeroLA.conditional 100000 table tree (by decide) checked
    (BB6.Agent43.Raw54ZeroLA.codes_nohalt _) h m hm

#print axioms root_reduction
#print axioms conditional_bound
#print axioms residual_addresses
end BB6.Agent43.Raw54ZeroLA.Joined

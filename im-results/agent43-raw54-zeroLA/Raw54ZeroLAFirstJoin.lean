import ZeroLAConditional
import ZeroLAPrefix
import Raw54ZeroLAGrowth
import Raw54ZeroLAOneRDCutRoot
import Raw54ZeroLAZeroLECutRoot
import Raw54ZeroLAZeroLCCutRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA.Root
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

def table : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,14,16,24,0,24,24]
def tree : Cut := .split 11 (4,false) (byCutMove [
.unresolved,
.unresolved,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLCCutRoot.table 1000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLCCutRoot.bound,
.closed (.cycle 3 14 false 3),
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLECutRoot.table 1000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAZeroLECutRoot.bound,
.unresolved,
.unresolved,
.unresolved,
.closed (.proven BB6.Agent43Raw54ZeroLA.p BB6.Agent43Raw54ZeroLA.never),
.closed (.cycle 3 9 false 3),
.closed (.cycle 7 14 true (-1)),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.closed (.cycle 10 7 false 2),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.bounded BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRDCutRoot.table 1000 BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRDCutRoot.bound,
.unresolved,
.unresolved])
theorem checked : check 100000 table 6 tree = true :=
  (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem residual_count : (residuals table 6 tree).length = 16 := by decide
theorem open_mass : openMass 6 6 tree = 156250000 := by decide

def remainingMoves : List Move := [⟨false,false,0⟩,⟨false,true,0⟩,⟨true,false,0⟩,⟨true,true,0⟩,⟨false,false,1⟩,⟨false,true,1⟩,⟨true,false,1⟩,⟨true,true,1⟩,⟨true,false,2⟩,⟨true,true,2⟩,⟨true,false,4⟩,⟨true,true,4⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]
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
end BB6.Agent43.Raw54ZeroLA.Root

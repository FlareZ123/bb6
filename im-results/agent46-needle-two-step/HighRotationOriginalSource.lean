import SpaceNeedleClosed
import AffineExactInverse

/-! Original-source specialization. Compile alongside the pinned Cryptids
dependency closure; the independent arithmetic transport is already checked. -/
namespace BB6.Agent46.HighRotation
open NeedleRotation.Asymmetric
open BusyBeaver.M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
open BB6.Agent48.SpaceNeedle

theorem original_inverse_transport (p t : Nat) :
    highLevelNext (.N p) = some (.N t) ↔
      ∃ q w, p+2=prev q w ∧ inverseEdge (t+2) q w :=
  transport_inverse (fun p t => highLevelNext (.N p) = some (.N t))
    oddTower highLevelNext_iff_oddTower oddTower_factor p t

#print axioms original_inverse_transport
end BB6.Agent46.HighRotation

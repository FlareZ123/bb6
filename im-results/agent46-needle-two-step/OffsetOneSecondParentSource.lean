import CancellationMidBandSource
import OffsetOneSecondParentArithmetic

open BusyBeaver.M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
open BB6.Agent48.SpaceNeedle
open BB6.Agent20.CancellationNat
open BB6.Agent20.CancellationGap
open BB6.Agent20.CancellationMidBand
open BB6.Agent20.NeedleGeneralInverse
open NeedleInverse
open BB6.Agent46.CancellationMidBandSource

namespace BB6.Agent46.OffsetOneSecondParent

/-- Lift the all-parameter adjacent-valuation exclusion through the complete
inverse of the pinned original high-level transition. Thus the forbidden
two-edge chain is excluded for authentic source transitions, not merely for
the synthetic parent relation. -/
theorem no_original_source_two_step_offset_one
    (r s e q q' : Nat)
    (hr : 50 ≤ r)
    (hlo : valuationA r ≤ (2*r-1)*s)
    (hhi : (r-1)*s + cancellation_threshold r + 3 ≤ valuationA r)
    (hy : 55*(e+2) =
      8*(2^(valuationA r))*P (2^(valuationA r)) r + 25)
    (hfirst :
      highLevelNext (.N (oddTower q (valuationA r+s-1))) = some (.N e))
    (hsecond :
      highLevelNext (.N (oddTower q' (valuationA r+s))) =
        some (.N (oddTower q (valuationA r+s-1)))) :
    False := by
  let w := valuationA r+s-1
  let y := e+2
  have hsrc1 :=
    (BB6.Agent20.SpaceNeedleGeneralInverse.original_source_inverse_iff
      (oddTower q w) e).mp hfirst
  rcases hsrc1 with ⟨q₀,w₀,hd₁,hmem₁⟩
  have hinj₁ := oddTower_injective q w q₀ w₀ hd₁
  rcases hinj₁ with ⟨hq,hv⟩
  subst q₀
  subst w₀
  have hmem₁' : (w,q) ∈ NeedleGeneralInverse.parents y := by
    simpa [y] using hmem₁
  have hparent₁ := (NeedleGeneralInverse.parents_spec q w y).mp hmem₁'
  have hfirstEq :
      y = (2^(w+1)+3)*q + 3*2^w + w + 3 := by
    simpa [NeedleInverse.den, NeedleInverse.bias] using hparent₁

  have hsrc₂ :=
    (BB6.Agent20.SpaceNeedleGeneralInverse.original_source_inverse_iff
      (oddTower q' (w+1)) (oddTower q w)).mp hsecond
  rcases hsrc₂ with ⟨q₁,w₁,hd₂,hmem₂⟩
  have hinj₂ := oddTower_injective q' (w+1) q₁ w₁ hd₂
  rcases hinj₂ with ⟨hq',hv'⟩
  subst q₁
  subst w₁
  have hmem₂' :
      (w+1,q') ∈ NeedleGeneralInverse.parents (oddTower q w+2) := by
    simpa using hmem₂
  have hparent₂ :=
    (NeedleGeneralInverse.parents_spec q' (w+1) (oddTower q w+2)).mp hmem₂'
  have hf := oddTower_factor q w
  rw [hf] at hparent₂
  have hsecondEq₀ :
      2^w*(2*q+3) =
        (2^(w+2)+3)*q' + 3*2^(w+1) + (w+1) + 3 := by
    simpa [NeedleInverse.den, NeedleInverse.bias] using hparent₂
  have hsecondEq :
      2^w*(2*q+3) =
        (2^(w+2)+3)*q' + 3*2^(w+1) + w + 4 := by
    omega

  have hy' : 55*y = 8*(2^(valuationA r))*P (2^(valuationA r)) r + 25 := by
    simpa [y] using hy
  exact no_second_parent_offset_one r s y q q' hr hlo hhi hy' hfirstEq hsecondEq

#print axioms no_original_source_two_step_offset_one

end BB6.Agent46.OffsetOneSecondParent

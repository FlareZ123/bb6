import OffsetOneSecondParentSource
import SecondDigitWideBandArithmetic

open BusyBeaver.M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
open BB6.Agent48.SpaceNeedle
open CancellationNat
open CancellationGap
open CancellationMidBand
open NeedleGeneralInverse
open NeedleInverse

namespace BB6.Agent46.SecondDigitWideBand

/-- Lift the enlarged immediate-parent exclusion through the complete inverse
of the pinned original high-level Space Needle transition. Thus this is a
source-level theorem, not merely a synthetic parent calculation. -/
theorem no_original_source_second_digit_wide_band_parent
    (r s e q : Nat)
    (hr : 50≤r)
    (hlo : valuationA r ≤ (2*r-1)*s)
    (hhi : (2*r-3)*s + 2*cancellation_threshold r + 16 ≤
      2*valuationA r)
    (hy : 55*(e+2) =
      8*(2^(valuationA r))*P (2^(valuationA r)) r + 25)
    (hsource :
      highLevelNext (.N (oddTower q (valuationA r+s-1))) =
        some (.N e)) :
    False := by
  let w := valuationA r+s-1
  let y := e+2
  have hsrc :=
    (BB6.Agent20.SpaceNeedleGeneralInverse.original_source_inverse_iff
      (oddTower q w) e).mp hsource
  rcases hsrc with ⟨q₀,w₀,hd₁,hmem₁⟩
  have hinj :=
    BB6.Agent46.OffsetOneSecondParent.oddTower_injective q w q₀ w₀ hd₁
  rcases hinj with ⟨hq,hv⟩
  subst q₀
  subst w₀
  have hmem₁' : (w,q) ∈ NeedleGeneralInverse.parents y := by
    simpa [y] using hmem₁
  have hparent :=
    (NeedleGeneralInverse.parents_spec q w y).mp hmem₁'
  have hparentEq :
      y=(2^(w+1)+3)*q+3*2^w+w+3 := by
    simpa [NeedleInverse.den,NeedleInverse.bias] using hparent
  have hy' :55*y=8*(2^(valuationA r))*P (2^(valuationA r)) r+25 := by
    simpa [y] using hy
  have hparentEq' :
      y=(2^(valuationA r+s-1+1)+3)*q+
        3*2^(valuationA r+s-1)+(valuationA r+s-1)+3 := by
    simpa only [w] using hparentEq
  have hparentEq'' :
      y=(2^(valuationA r+s)+3)*q+
        3*2^(valuationA r+s-1)+valuationA r+s+2 := by
    have hsum :1≤valuationA r+s := by omega
    rw [Nat.sub_add_cancel hsum,
      show valuationA r+s-1+3=valuationA r+s+2 by omega] at hparentEq'
    exact hparentEq'
  have hno :=
    no_second_digit_wide_band_parent r s y hr hy' hlo hhi
  exact hno ⟨q,hparentEq''⟩

#print axioms no_original_source_second_digit_wide_band_parent

end BB6.Agent46.SecondDigitWideBand

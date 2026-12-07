import TerminalLongFilters
set_option exponentiation.threshold 3000
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry
theorem separated_source_floor {k j h z c a d A D r g : Nat} {v : List Letter}
    (hr : Root z c) (hc : c=1∨c=2) (h0 : HighBlock h z c a d)
    (hs : Guarded ((List.replicate r .far++v)++List.replicate g .far) a d A D)
    (hv0 : ∃ w, v=.high::w) (hv1 : ∃ w, v=w++[.high])
    (hb : 2≤wordWeight v) (hj : k+1≤2^j)
    (hbig : scaledCut (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) j g+
      scaledExp (wordWeight v) ((24*k+21-2*g)/(wordWeight v+2*r)) g+2≤wordWeight v+2*r)
    (ht : 7*A+42*k+58=16*2^(24*k+21))
    (hlo : A+1≤D) (hhi : D≤3*A+1) (hphase : (D-A)%2=1) :
    highCount v%6=4 ∧ 4≤wordWeight v ∧ 15≤(coeffs v).q ∧ 2^2470<k+1 := by
  by_cases hg : g=0
  · subst g
    have hs' : Guarded (List.replicate r .far++v) a d A D := by simpa using hs
    have hb' : longCut (wordWeight v) ((24*k+21)/(wordWeight v+2*r)) j+
      longExp (wordWeight v) ((24*k+21)/(wordWeight v+2*r))+2≤wordWeight v+2*r := by
        simpa [scaledCut,scaledExp,longCut,longExp] using hbig
    obtain ⟨_,hH,hW,hq,hfloor,_,_⟩ :=
      long_root_parametric hr hc h0 hs' hv0 hv1 hb hj hb' ht hlo hhi hphase
    exact ⟨hH,by omega,by omega,hfloor⟩
  · obtain ⟨hH,hW,hq,hfloor⟩ :=
      terminal_source_floor hr hc h0 hs hv0 hv1 hb (by omega) hj hbig ht hlo hhi hphase
    have hp : (2:Nat)^2470≤2^2813 := Nat.pow_le_pow_right (by decide) (by decide)
    exact ⟨hH,hW,hq,by omega⟩
#print axioms separated_source_floor
end BB6.Agent2F321LongTail

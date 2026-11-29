import BlankD2ThreeRejoins
import D2FourthArithmetic
import D2Q4LongRejoin

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Fourth
open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent37D2Arithmetic BB6.Agent37D2Three BB6.Agent37D2FourthArithmetic

private theorem append_regular (n k : Nat) (c : Cfg) (s t : DRegular.L)
    (hs : ObsEq (run n c) (DRegularSource.sourceSection s))
    (hc : DRegular.Canon s) (hr : DRegular.run k s = some t) :
    ObsEq (run (n + DRegular.accumulated k s) c)
      (DRegularSource.sourceSection t) :=
  source_chain n (DRegular.accumulated k s) c
    (DRegularSource.sourceSection s) (DRegularSource.sourceSection t)
    hs (BB6.DRegularSourceShift.paired_original_run s t k 0 hc hr).1

private theorem relabel_close (s s' z : DRegular.L) (n : Nat)
    (hs : s = s')
    (h : ObsEq (run n (DRegularSource.sourceSection s'))
      (DRegularSource.sourceSection z)) :
    ObsEq (run n (DRegularSource.sourceSection s))
      (DRegularSource.sourceSection z) := by
  subst s'
  exact h

private def root := BB6.Agent36.sourceBlank (2 : Fin 6)
def time4 := time3 + DRegular.accumulated 215 rejoin3 + BB6.Agent37D2Q4Long.longTime m4

theorem root_D2_fourth_reentry :
    ObsEq (run time4 root) (DRegularSource.sourceSection rejoin4) := by
  have hstart := append_regular time3 215 root rejoin3 terminal4
    root_D2_third_reentry rejoin3_canon run4
  have hclose : ObsEq (run (BB6.Agent37D2Q4Long.longTime m4)
      (DRegularSource.sourceSection terminal4)) (DRegularSource.sourceSection rejoin4) :=
    relabel_close terminal4 ⟨243*m4+16,4,1⟩ rejoin4 _ terminal4_eq
      (BB6.Agent37D2Q4Long.long_rejoin m4)
  exact source_chain _ _ _ _ _ hstart hclose

theorem root_D2_halts_iff_rejoin4 :
    BB6.Agent36.SourceHalts root ↔
      BB6.Agent36.SourceHalts (DRegularSource.sourceSection rejoin4) :=
  (BB6.Agent36.halts_after_exact_prefix time4 root (run time4 root) rfl).trans
    (BB6.Agent36.source_halts_iff_obsEq root_D2_fourth_reentry)

#print axioms root_D2_fourth_reentry
#print axioms root_D2_halts_iff_rejoin4
end BB6.Agent37D2Fourth

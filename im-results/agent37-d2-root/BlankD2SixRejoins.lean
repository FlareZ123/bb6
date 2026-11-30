import BlankD2FourthRejoin
import D2FifthSixthArithmetic
import D2EARejoin

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Six
open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent37D2Fourth BB6.Agent37D2FourthArithmetic
open BB6.Agent37D2FifthSixthArithmetic BB6.Agent37D2EARejoin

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
    ObsEq (run n (DRegularSource.sourceSection s)) (DRegularSource.sourceSection z) := by
  subst s'
  exact h

private def root := BB6.Agent36.sourceBlank (2 : Fin 6)
def time5 := time4 + DRegular.accumulated 1916 rejoin4 + cost4 t5
def time6 := time5 + DRegular.accumulated 833 rejoin5 + cost8 t6

theorem root_D2_fifth_reentry :
    ObsEq (run time5 root) (DRegularSource.sourceSection rejoin5) := by
  have hstart := append_regular time4 1916 root rejoin4 terminal5
    root_D2_fourth_reentry rejoin4_canon run5
  have hclose : ObsEq (run (cost4 t5) (DRegularSource.sourceSection terminal5))
      (DRegularSource.sourceSection rejoin5) :=
    relabel_close terminal5 ⟨9*t5+10,4,1⟩ rejoin5 _ terminal5_eq (close4 t5)
  exact source_chain _ _ _ _ _ hstart hclose

theorem root_D2_sixth_reentry :
    ObsEq (run time6 root) (DRegularSource.sourceSection rejoin6) := by
  have hstart := append_regular time5 833 root rejoin5 terminal6
    root_D2_fifth_reentry rejoin5_canon run6
  have hclose : ObsEq (run (cost8 t6) (DRegularSource.sourceSection terminal6))
      (DRegularSource.sourceSection rejoin6) :=
    relabel_close terminal6 ⟨9*t6+10,8,1⟩ rejoin6 _ terminal6_eq (close8 t6)
  exact source_chain _ _ _ _ _ hstart hclose

theorem root_D2_halts_iff_rejoin6 :
    BB6.Agent36.SourceHalts root ↔
      BB6.Agent36.SourceHalts (DRegularSource.sourceSection rejoin6) :=
  (BB6.Agent36.halts_after_exact_prefix time6 root (run time6 root) rfl).trans
    (BB6.Agent36.source_halts_iff_obsEq root_D2_sixth_reentry)

#print axioms root_D2_fifth_reentry
#print axioms root_D2_sixth_reentry
#print axioms root_D2_halts_iff_rejoin6
end BB6.Agent37D2Six

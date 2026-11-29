import FourRootAnchorSource
import D2Arithmetic
import D2Q4Rejoin

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Three

open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent37D2Arithmetic

private theorem close1 (t : Nat) :
    ObsEq
      (run (BB6.Agent32EAll.duration (3*t) 8 + BB6.Agent25BGeneral.bCost t)
        (DRegularSource.sourceSection ⟨9*t+4,9,1⟩))
      (DRegularSource.sourceSection ⟨64*t+35,1,5⟩) := by
  have h : 64*t+21+2*7 = 64*t+35 := by omega
  simpa only [h] using BB6.Agent25BGeneral.exceptional_EB_general t 7

private theorem close3 (t : Nat) :
    ObsEq
      (run (BB6.Agent32EAll.duration (3*t) 2 + BB6.Agent25BGeneral.bCost t)
        (DRegularSource.sourceSection ⟨9*t+4,3,1⟩))
      (DRegularSource.sourceSection ⟨64*t+23,1,5⟩) := by
  have h : 64*t+21+2*1 = 64*t+23 := by omega
  simpa only [h] using BB6.Agent25BGeneral.exceptional_EB_general t 1

/-- Keep all source transports generic in the large numerical inputs,
    so elaboration never has to compare unfolded primitive executions. -/
private theorem obs_of_eq {c d : Cfg} (h : c = d) : ObsEq c d := by
  subst d
  exact ⟨BB6.Padding.tapeEq_refl _, rfl, BB6.Padding.tapeEq_refl _, rfl⟩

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
private def cost1 := BB6.Agent32EAll.duration (3*t1) 8 + BB6.Agent25BGeneral.bCost t1
private def cost2 := BB6.Agent37D2Q4.q4Time m2
private def cost3 := BB6.Agent32EAll.duration (3*t3) 2 + BB6.Agent25BGeneral.bCost t3

def time1 : Nat := 92 + DRegular.accumulated 9458 seed15 + cost1

theorem root_D2_first_reentry :
    ObsEq (run time1 root) (DRegularSource.sourceSection rejoin1) := by
  have h0 : run 92 root = DRegularSource.sourceSection seed15 := by
    exact BB6.Agent36.root_D2_to_seed15
  have hstart := append_regular 92 9458 root seed15 terminal1
    (obs_of_eq h0) seed15_canon run1
  have hclose : ObsEq (run cost1 (DRegularSource.sourceSection terminal1))
      (DRegularSource.sourceSection rejoin1) :=
    relabel_close terminal1 ⟨9*t1+4,9,1⟩ rejoin1 cost1 terminal1_eq (close1 t1)
  exact source_chain (92 + DRegular.accumulated 9458 seed15) cost1 root
    (DRegularSource.sourceSection terminal1) (DRegularSource.sourceSection rejoin1)
    hstart hclose

def time2 : Nat := time1 + DRegular.accumulated 3229 rejoin1 + cost2

theorem root_D2_second_reentry :
    ObsEq (run time2 root) (DRegularSource.sourceSection rejoin2) := by
  have hstart := append_regular time1 3229 root rejoin1 terminal2
    root_D2_first_reentry rejoin1_canon run2
  have hclose : ObsEq (run cost2 (DRegularSource.sourceSection terminal2))
      (DRegularSource.sourceSection rejoin2) :=
    relabel_close terminal2 ⟨27*m2+7,4,1⟩ rejoin2 cost2 terminal2_eq
      (BB6.Agent37D2Q4.q4_rejoin m2)
  exact source_chain (time1 + DRegular.accumulated 3229 rejoin1) cost2 root
    (DRegularSource.sourceSection terminal2) (DRegularSource.sourceSection rejoin2)
    hstart hclose

def time3 : Nat := time2 + DRegular.accumulated 7946 rejoin2 + cost3

theorem root_D2_third_reentry :
    ObsEq (run time3 root) (DRegularSource.sourceSection rejoin3) := by
  have hstart := append_regular time2 7946 root rejoin2 terminal3
    root_D2_second_reentry rejoin2_canon run3
  have hclose : ObsEq (run cost3 (DRegularSource.sourceSection terminal3))
      (DRegularSource.sourceSection rejoin3) :=
    relabel_close terminal3 ⟨9*t3+4,3,1⟩ rejoin3 cost3 terminal3_eq (close3 t3)
  exact source_chain (time2 + DRegular.accumulated 7946 rejoin2) cost3 root
    (DRegularSource.sourceSection terminal3) (DRegularSource.sourceSection rejoin3)
    hstart hclose

/-- The third reentry preserves the all-time halting question, not just
    bounded reachability. -/
theorem root_D2_halts_iff_rejoin3 :
    BB6.Agent36.SourceHalts (BB6.Agent36.sourceBlank (2 : Fin 6)) ↔
      BB6.Agent36.SourceHalts (DRegularSource.sourceSection rejoin3) := by
  exact (BB6.Agent36.halts_after_exact_prefix time3 root (run time3 root) rfl).trans
    (BB6.Agent36.source_halts_iff_obsEq root_D2_third_reentry)

/-- The time of the third reentry includes the final B macro. -/
theorem time3_ge_last_b : BB6.Agent25BGeneral.bCost t3 ≤ time3 := by
  unfold time3 cost3
  omega

/-- A live third reentry excludes all earlier halting times by absorption. -/
private theorem no_early_halt (T k : Nat) (c : Cfg)
    (hk : k ≤ T) (hT : (run T c).st = 5) :
    (run k c).st ≠ 6 := by
  intro hh
  have hsplit : k+(T-k)=T := by omega
  have he : (run (k+(T-k)) c).st = 6 := by
    rw [run_add, BB6.Agent36.run_terminal _ _ hh]
    exact hh
  rw [hsplit,hT] at he
  contradiction

private theorem section_state (s : DRegular.L) :
    (DRegularSource.sourceSection s).st = 5 := by
  rfl

private theorem obs_live (c : Cfg) (s : DRegular.L)
    (h : ObsEq c (DRegularSource.sourceSection s)) : c.st = 5 := by
  have hs := h.2.2.2
  change c.st = (DRegularSource.sourceSection s).st at hs
  exact hs.trans (section_state s)

theorem root_D2_no_halt_before_time3 (k : Nat) (hk : k ≤ time3) :
    (run k (BB6.Agent36.sourceBlank (2 : Fin 6))).st ≠ 6 :=
  no_early_halt time3 k root hk
    (obs_live (run time3 root) rejoin3 root_D2_third_reentry)

#print axioms time3_ge_last_b
#print axioms root_D2_no_halt_before_time3

#print axioms root_D2_first_reentry
#print axioms root_D2_second_reentry
#print axioms root_D2_third_reentry
#print axioms root_D2_halts_iff_rejoin3

end BB6.Agent37D2Three

import F067RayStart
import F067RayTerminalTrace
import F067RayBridge
import F067ExactNumber
import ChampionPow1024

namespace BB6.Agent3F067
open BB6BlockFAR F067Cost BB6.Agent3F067Phase2Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem initialSummary_check : summarize initialDigits = initialSummary := by
  rw [initialDigits_check]
  decide +kernel

theorem phase2_summary_eq :
    summarize (foldDigits 7029 initialDigits) = closedSummary 7029 initialSummary := by
  have h := fold_summary_exact 7029 0 0 initialDigits
  rw [initialSummary_check,← closedFold_correct] at h
  exact (congrArg Prod.snd h).symm

theorem phase2_weight_eq :
    foldWeight 7029 0 0 initialDigits = closedWeight 7029 0 0 initialSummary := by
  have h := fold_summary_exact 7029 0 0 initialDigits
  rw [initialSummary_check,← closedFold_correct] at h
  exact (congrArg Prod.fst h).symm

theorem terminal_cost_check :
    runPhase3Count 186 (bodyStackRLE 1 21090)
      (summarize (foldDigits 7029 initialDigits)) =
      some (terminalAffine.eval (closedSummary 7029 initialSummary)) := by
  rw [phase2_summary_eq,runPhase3Count_form]
  change (runPhase3Form 186 terminalS0).map _ = _
  rw [terminalForm0]
  rfl

theorem f067_native_halt :
    ∃ x, BB6BlockFAR.run machine f067Moves BB6BlockFAR.primBlank = some x ∧
      (BB6BlockFAR.primStep machine x).isNone := by
  have h1 := phase1_reach
  have h2 := body_cycles_all 7029 0 0 initialDigits initialDigits_ne_nil
  change TopStep _ (TowerA3 initialDigits (bodyStack 56233 3))
    (TowerA3 (foldDigits 7029 initialDigits) (bodyStack 1 21090)) at h2
  rw [phase2_weight_eq] at h2
  obtain ⟨cfg,h3,hh⟩ := runPhase3Count_sound 186 (bodyStackRLE 1 21090)
    (foldDigits 7029 initialDigits) (foldDigits_ne_nil 7029 initialDigits initialDigits_ne_nil)
    _ terminal_cost_check
  rw [evalRLE_bodyStackRLE] at h3
  exact ⟨cfg,ReachesIn.trans (ReachesIn.trans h1 h2) h3,hh⟩

open BB6Coverage BB6.Agent13BlankDelay in
theorem f067_weighted_cover : Cover (WeightedBound (2^32768)) ctr := by
  obtain ⟨x,hs,hh⟩ := f067_native_halt
  have hc := weighted_of_source f067Moves x hs hh
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (hc.sound m hm k d hk hd) f067Moves_bound

open BB6Coverage in
theorem f067_attained : Attainable (f067Moves+1) := by
  obtain ⟨x,hs,hh⟩ := f067_native_halt
  exact attained_of_source f067Moves x hs hh

open BB6Coverage BB6.Agent13BlankDelay BB6ChampionArithmetic in
theorem f067_champion_cover : Cover (WeightedBound (proposedTM63Moves+7)) ctr := by
  apply Cover.leaf
  intro m hm k d hk hd
  exact Nat.le_trans (f067_weighted_cover.sound m hm k d hk hd)
    BB6.Agent3ChampionPow1024.champion_score_ge_pow32768

#print axioms f067_native_halt
#print axioms f067_weighted_cover
#print axioms f067_attained
#print axioms f067_champion_cover
end BB6.Agent3F067

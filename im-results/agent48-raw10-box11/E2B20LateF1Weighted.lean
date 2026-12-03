import E2B20LateF1Witness
import Box11BranchCore

namespace BB6.Agent48LateF1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent49Box6 BB6.Agent48Box12
set_option maxHeartbeats 0

/-- All 25 completions, with at most five blank-prefix steps. -/
theorem weighted (B : Nat) (hB : 580812725 ≤ B)
    (m : Machine) (hm : compatible (fromCodes codes) m) : WeightedBound B m := by
  rw [← table_eq] at hm
  by_cases hf : m (5,true)=none
  · obtain ⟨z,hz,hq,hl⟩ := exact_first_hole
    have H := (run_project table 580812719 start).trans hz
    cases he : zrun table 580812719 start with
    | none => simp [he] at H
    | some a =>
      have hp : project a = z := by simpa only [he,Option.map_some,Option.some.injEq] using H
      have hr := zrun_sound table m hm 580812719 start a he
      rw [start_embed] at hr
      have hq' : a.q=5 := (congrArg Z0.q hp).trans hq
      have hl' : a.l.headD false=true := (congrArg (fun c : Z0 => c.l.headD false) hp).trans hl
      have hslot : readSlot (embed a) = (5,true) := by rw [read_embed,hq',hl']
      have hn : run m (580812719+1) BB6Coverage.blank = none := by
        rw [run_append,hr]
        simp [run,rawStep,hslot,hf]
      apply ordinary_weighted B 580812720 (by omega) m
      right
      exact ⟨580812719,by decide,⟨by rw [hr]; rfl,hn⟩⟩
  · have htotal : ∀ s : Slot, ∃ mv : Move, m s = some mv := by
      intro s; rcases s with ⟨q,b⟩
      have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
        have hq := q.isLt; omega
      rcases h with h|h|h|h|h|h <;> subst q <;> cases b
      all_goals first | exact ⟨_,hm _ _ rfl⟩ | (cases he : m (5,true) with | none => exact False.elim (hf he) | some mv => exact ⟨mv,rfl⟩)
    have hnever : NeverHalts m := by
      intro n
      induction n with
      | zero => simp [run]
      | succ n ih =>
        rw [run_append]
        cases he : run m n BB6Coverage.blank with
        | none =>
          change (run m n BB6Coverage.blank).isSome = true at ih
          rw [he] at ih
          contradiction
        | some a =>
          obtain ⟨mv,hv⟩ := htotal (readSlot a)
          simp [he,run,rawStep,hv]
    intro k d hk hd
    have h := hnever (k+1)
    rw [hk.2] at h
    contradiction

#print axioms weighted
end BB6.Agent48LateF1

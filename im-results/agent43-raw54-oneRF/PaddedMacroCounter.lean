import ZipAuditCore
import SweepPumping
namespace BB6.Agent43.PaddedMacroCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6Coverage.Agent10ZipAudit

/-- The finite right-hand digit supply can be chosen arbitrarily large at the
blank seed. Each positive macro consumes at most one digit, so no global
infinite tape representation or numerical growth estimate is necessary. -/
theorem many {D : Type} (p : PartialMachine) (C : Nat → List D → Z0)
    (step : ∀ k d ds, ∃ t k' ds', 0<t ∧ ds.length ≤ ds'.length ∧
      run0 p t (C k (d::ds)) = some (C k' ds'))
    (n k : Nat) (ds : List D) (h : n ≤ ds.length) :
    ∃ t k' ds', n≤t ∧ run0 p t (C k ds) = some (C k' ds') := by
  induction n generalizing k ds with
  | zero => exact ⟨0,k,ds,by omega,rfl⟩
  | succ n ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      obtain ⟨t,k',ds',ht,hlen,hr⟩ := step k d ds
      obtain ⟨u,k'',ds'',hu,hs⟩ := ih k' ds' (by simp at h; omega)
      exact ⟨t+u,k'',ds'',by omega,join0 hr hs⟩

theorem padded_blank (L R : List Bool) (hl : L.all (!·) = true) (hr : R.all (!·) = true) :
    embed ⟨0,0,L,R⟩ = blank := by
  unfold embed blank
  congr 1
  funext x
  change (if x ≤ 0 then L.getD (0-x).toNat false else R.getD (x-0-1).toNat false) = false
  rw [zeros_getD L hl,zeros_getD R hr]
  split <;> rfl

theorem never {D : Type} (p : PartialMachine) (C : Nat → List D → Z0) (zero : D)
    (L R : Nat → List Bool) (entry : Nat)
    (hl : ∀ n, (L n).all (!·) = true) (hr : ∀ n, (R n).all (!·) = true)
    (seed : ∀ n, run0 p entry ⟨0,L n,R n⟩ = some (C 0 (List.replicate n zero)))
    (step : ∀ k d ds, ∃ t k' ds', 0<t ∧ ds.length ≤ ds'.length ∧
      run0 p t (C k (d::ds)) = some (C k' ds'))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,k',ds',ht,h⟩ := many p C step n 0 (List.replicate n zero) (by simp)
  have hs := join0 (seed n) h
  let z : Z := ⟨0,0,L n,R n⟩
  have hz := (run_project p (entry+t) z).trans hs
  cases he : zrun p (entry+t) z with
  | none => simp [he] at hz
  | some w =>
    have hrun := zrun_sound p m hm (entry+t) z w he
    have hb : embed z = blank := padded_blank _ _ (hl n) (hr n)
    rw [hb,show entry+t=n+(entry+t-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (entry+t-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl
#print axioms never
end BB6.Agent43.PaddedMacroCounter

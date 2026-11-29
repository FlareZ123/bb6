import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9GuardedRightFrame
open BB6Coverage BB6Coverage.Agent31Pump

def extend (z : Z0) (R : List Bool) : Z0 := ⟨z.q,z.l,z.r++R⟩
def guardedStep (p : PartialMachine) (z : Z0) : Option Z0 := do
  let mv ← (p (z.q,z.l.headD false)).bind id
  if mv.right && z.r.isEmpty then none else some (move0 mv z)
def guardedRun (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => (guardedStep p z).bind (guardedRun p n)

theorem guardedStep_frame (p : PartialMachine) (z w : Z0) (R : List Bool)
    (h : guardedStep p z = some w) : step0 p (extend z R) = some (extend w R) := by
  unfold guardedStep at h
  cases ht : (p (z.q,z.l.headD false)).bind id with
  | none => rw [ht] at h; contradiction
  | some mv =>
    rw [ht] at h
    cases hd : mv.right with
    | false =>
      simp [hd] at h
      subst w
      unfold step0
      change (((p (z.q,z.l.headD false)).bind id).map _) = _
      rw [ht]
      simp [extend,move0,hd]
    | true =>
      cases hr : z.r with
      | nil => simp [hd,hr] at h
      | cons a r =>
        simp [hd,hr] at h
        subst w
        unfold step0
        change (((p (z.q,z.l.headD false)).bind id).map _) = _
        rw [ht]
        simp [extend,move0,hd,hr]

theorem guardedRun_frame (p : PartialMachine) (n : Nat) (z w : Z0) (R : List Bool)
    (h : guardedRun p n z = some w) : run0 p n (extend z R) = some (extend w R) := by
  induction n generalizing z w with
  | zero => simpa [guardedRun,run0] using congrArg (Option.map (fun x => extend x R)) h
  | succ n ih =>
    cases hs : guardedStep p z with
    | none => simp [guardedRun,hs] at h
    | some y =>
      have hf := guardedStep_frame p z y R hs
      simp only [run0,hf,Option.bind_some]
      exact ih y w (by simpa only [guardedRun,hs,Option.bind_some] using h)

#print axioms guardedRun_frame
end BB6.Agent9GuardedRightFrame

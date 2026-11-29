import D1DirectTraceCycle
import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1TenPump
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6.Agent6NormalizedPrefix BB6.Agent31ThreeHole

def p (w : Bool) : PartialMachine := FAR.fromCodes [7,19,11,if w then 8 else 7,14,3,10,13,23,16,1,24]

def appendTail (left : Bool) (z : Z0) (S : List Bool) : Z0 :=
  if left then ⟨z.q,z.l++S,z.r⟩ else ⟨z.q,z.l,z.r++S⟩

def guardedStep (p : PartialMachine) (left : Bool) (z : Z0) : Option Z0 :=
  if left && z.l.isEmpty then none else
  match p (z.q,z.l.headD false) with
  | some (some mv) => if !left && mv.right && z.r.isEmpty then none else some (move0 mv z)
  | _ => none

theorem guardedStep_sound (p : PartialMachine) (left : Bool) (z t : Z0) (S : List Bool)
    (h : guardedStep p left z = some t) :
    step0 p (appendTail left z S) = some (appendTail left t S) := by
  rcases z with ⟨q,l,r⟩
  cases he : p (q,l.headD false) with
  | none => cases left <;> cases l <;> simp [List.headD] at he <;> simp [guardedStep,he] at h
  | some a =>
    cases a with
    | none => cases left <;> cases l <;> simp [List.headD] at he <;> simp [guardedStep,he] at h
    | some mv =>
      cases left <;> cases l <;> cases r <;> cases hd : mv.right <;>
        simp [List.headD] at he <;> simp [guardedStep,he,hd] at h
      all_goals subst t
      all_goals simp [appendTail,step0,move0,he,hd]

def guardedRun (p : PartialMachine) (left : Bool) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => (guardedStep p left z).bind (guardedRun p left n)

theorem guardedRun_sound (p : PartialMachine) (left : Bool) (n : Nat) (z t : Z0) (S : List Bool)
    (h : guardedRun p left n z = some t) :
    run0 p n (appendTail left z S) = some (appendTail left t S) := by
  induction n generalizing z with
  | zero => cases Option.some.inj h; rfl
  | succ n ih =>
    cases hs : guardedStep p left z with
    | none => simp [guardedRun,hs] at h
    | some u =>
      have hu : guardedRun p left n u = some t := by simpa only [guardedRun,hs,Option.bind_some] using h
      rw [run0,guardedStep_sound p left z u S hs]
      exact ih u hu

#print axioms guardedRun_sound
end BB6.Agent6D1TenPump

import F067RayPhase3
import F067Phase3Affine

namespace BB6.Agent3F067
open F067Cost
open BB6.Agent3F067Phase3Affine (Form pullMany pullTickStep haltForm pullMany_correct pullTickStep_correct haltForm_correct)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem prependMany_affine (ps : List Nat) (a : Summary) :
    prependMany ps a = BB6.Agent3F067Phase3Affine.prependMany ps a := by
  induction ps with
  | nil => rfl
  | cons k ps ih =>
    simp only [prependMany,BB6.Agent3F067Phase3Affine.prependMany,ih]
    rfl

def runPhase3Form : Nat → RLEStack → Option Form
  | 0, _ => none
  | fuel+1, s =>
    let p := peelA3Loop 35 [] s
    match runSubSim 400 false true p.2 with
    | .stepped c s' => (runPhase3Form fuel s').map (fun f => pullMany p.1 (pullTickStep c f))
    | .halted c => some (pullMany p.1 (haltForm c))
    | .abort => none

theorem runPhase3Count_form (fuel : Nat) (s : RLEStack) (a : Summary) :
    runPhase3Count fuel s a = (runPhase3Form fuel s).map (fun f => f.eval a) := by
  induction fuel generalizing s a with
  | zero => rfl
  | succ fuel ih =>
    simp only [runPhase3Count,runPhase3Form,prependMany_affine]
    cases hs : runSubSim 400 false true (peelA3Loop 35 [] s).2 with
    | abort => simp [hs]
    | halted c => simp only [hs,Option.map_some,pullMany_correct,haltForm_correct]
    | stepped c t =>
      simp only [hs]
      rw [ih]
      cases hr : runPhase3Form fuel t with
      | none => simp [hr]
      | some f =>
        simp only [hr,Option.map_some,pullMany_correct,pullTickStep_correct]
        rfl

theorem form_step (n : Nat) (s u t : RLEStack) (ps : List Nat) (c : Nat) (f : Form)
    (hp : peelA3Loop 35 [] s = (ps,u))
    (hs : runSubSim 400 false true u = .stepped c t)
    (hr : runPhase3Form n t = some f) :
    runPhase3Form (n+1) s = some (pullMany ps (pullTickStep c f)) := by
  simp only [runPhase3Form,hp,hs,hr,Option.map_some]

theorem form_halt (n : Nat) (s u : RLEStack) (ps : List Nat) (c : Nat)
    (hp : peelA3Loop 35 [] s = (ps,u))
    (hs : runSubSim 400 false true u = .halted c) :
    runPhase3Form (n+1) s = some (pullMany ps (haltForm c)) := by
  simp only [runPhase3Form,hp,hs]

#print axioms runPhase3Count_form
end BB6.Agent3F067

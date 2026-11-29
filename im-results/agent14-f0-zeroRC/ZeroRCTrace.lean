import ZeroRCFastBatch
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent14F0ZeroRCRecursive
open BB6Coverage BB6Coverage.Agent31Pump

inductive Action where
  | micro (n : Nat)
  | eval (w : List Sym)
  | push (m : Nat) (w : List Sym)
  | overflow (m : Nat)
  deriving Repr

def evalAction (a : Action) (z : Z0) : Option (Nat × Z0) :=
  match a with
  | .micro n => (run0 ctr n z).map fun u => (n,u)
  | .eval w => if z = D (wordBits w) z.r then
      (batch w true 1).map fun (n,u) => (n,F (wordBits u) z.r)
    else none
  | .push m w => if z = D (rep O m ++ Q ++ wordBits w) z.r then
      some (9*m+10,D (wordBits w) (marker m++z.r))
    else none
  | .overflow m => if z = D (rep O m++S) z.r then
      some (22+9*m,⟨5,[true,false,true,true,true],marker m++z.r⟩)
    else none

theorem evalAction_sound (a : Action) (z u : Z0) (n : Nat)
    (h : evalAction a z = some (n,u)) : run0 ctr n z = some u := by
  cases a with
  | micro m =>
    simp only [evalAction] at h
    cases hr : run0 ctr m z with
    | none => simp [hr] at h
    | some v => simp [hr] at h; rcases h with ⟨rfl,rfl⟩; exact hr
  | eval w =>
    simp only [evalAction] at h
    split at h
    next hz =>
      cases hb : batch w true 1 with
      | none => simp [hb] at h
      | some p =>
        rcases p with ⟨t,v⟩
        simp [hb] at h
        rcases h with ⟨rfl,rfl⟩
        exact (congrArg (run0 ctr t) hz).trans (checkedE w v t hb z.r)
    next => contradiction
  | push m w =>
    simp only [evalAction] at h
    split at h
    next hz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact (congrArg (run0 ctr (9*m+10)) hz).trans (dPush m (wordBits w) z.r)
    next => contradiction
  | overflow m =>
    simp only [evalAction] at h
    split at h
    next hz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact (congrArg (run0 ctr (22+9*m)) hz).trans (dOverflow m z.r)
    next => contradiction

def evalTrace : List Action → Z0 → Option (Nat × Z0)
  | [], z => some (0,z)
  | a::as, z => do
      let (n,u) ← evalAction a z
      let (m,v) ← evalTrace as u
      pure (n+m,v)

theorem evalTrace_sound (as : List Action) (z u : Z0) (n : Nat)
    (h : evalTrace as z = some (n,u)) : run0 ctr n z = some u := by
  induction as generalizing z u n with
  | nil => simp [evalTrace] at h; rcases h with ⟨rfl,rfl⟩; rfl
  | cons a as ih =>
    cases ha : evalAction a z with
    | none => simp [evalTrace,ha] at h
    | some p =>
      rcases p with ⟨t,v⟩
      cases hs : evalTrace as v with
      | none => simp [evalTrace,ha,hs] at h
      | some p =>
        rcases p with ⟨s,w⟩
        simp [evalTrace,ha,hs] at h
        rcases h with ⟨rfl,rfl⟩
        exact join0 (evalAction_sound a z v t ha) (ih v w s hs)

#print axioms evalTrace_sound
end BB6.Agent14F0ZeroRCRecursive

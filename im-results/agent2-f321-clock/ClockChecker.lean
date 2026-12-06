import ClockSymbolic

namespace BB6.Agent2F321Clock

def symShift (c : SCfg) : Option (SCfg × Lin) :=
  if c.dr then
    match c.R with
    | [] => none
    | s::r =>
      if c.q=2 ∧ s.b=[false,true] then
        some (⟨2,true,⟨[true,true],s.e⟩::c.L,r⟩,s.e.scale 4)
      else none
  else
    match c.L with
    | [] => none
    | s::l =>
      if c.q=4 ∧ s.b=[true,true] then
        some (⟨4,false,l,⟨[true,false],s.e⟩::c.R⟩,s.e.scale 2)
      else if c.q=1 ∧ s.b=[true,true] then
        some (⟨1,false,l,⟨[false,true],s.e⟩::c.R⟩,s.e.scale 2)
      else none

theorem symShift_sound {c d k} (h : symShift c=some (d,k)) (v : Env) :
    Run true (k.eval v) (c.den v) (d.den v) := by
  rcases c with ⟨q,dr,L,R⟩
  cases dr
  · cases L with
    | nil => simp [symShift] at h
    | cons s l =>
      simp only [symShift,Bool.false_eq_true,if_false] at h
      split at h
      · rename_i hp
        simp at h; rcases h with ⟨rfl,rfl⟩
        simp only [SCfg.den,denSide_cons,eval_scale,hp.1,hp.2]
        exact shiftE (s.e.eval v) (denSide v l) (denSide v R)
      · split at h
        · rename_i hp
          simp at h; rcases h with ⟨rfl,rfl⟩
          simp only [SCfg.den,denSide_cons,eval_scale,hp.1,hp.2]
          exact shiftB (s.e.eval v) (denSide v l) (denSide v R)
        · simp at h
  · cases R with
    | nil => simp [symShift] at h
    | cons s r =>
      simp only [symShift,if_true] at h
      split at h
      · rename_i hp
        simp at h; rcases h with ⟨rfl,rfl⟩
        simp only [SCfg.den,denSide_cons,eval_scale,hp.1,hp.2]
        exact shiftC (s.e.eval v) (denSide v L) (denSide v r)
      · simp at h

-- Prefix rewrite implementing the one permitted .app rule in the selected certificates.
def symIter (a b : Lin) (c : SCfg) : Option (SCfg × Lin) :=
  match c.L,c.R with
  | s::t::l,u::r =>
    if c.q=4 ∧ c.dr=true ∧ s=one [false] ∧ t=⟨[false,true],a⟩ ∧ u=⟨[true,false],b⟩ then
      some (⟨4,true,s::⟨t.b,a.add b⟩::l,⟨u.b,lc 0⟩::r⟩,b.scale 4)
    else none
  | _,_ => none

theorem symIter_sound {a b c d k} (h : symIter a b c=some (d,k)) (v : Env) :
    Run true (k.eval v) (c.den v) (d.den v) := by
  rcases c with ⟨q,dr,L,R⟩
  cases L with
  | nil => simp [symIter] at h
  | cons s L =>
    cases L with
    | nil => simp [symIter] at h
    | cons t l =>
      cases R with
      | nil => simp [symIter] at h
      | cons u r =>
        simp only [symIter] at h
        split at h
        · rename_i hp
          rcases hp with ⟨rfl,rfl,rfl,rfl,rfl⟩
          simp at h; rcases h with ⟨rfl,rfl⟩
          simp only [SCfg.den,denSide_cons,one_b,one_e,eval_const,rep_one,eval_scale,eval_add,rep_zero,List.nil_append,List.singleton_append]
          exact iterE (b.eval v) (a.eval v) (denSide v l) (denSide v r)
        · simp at h

def symRewrite (left : Bool) (p : Nat) (op : RW) (c : SCfg) : Option SCfg :=
  if left then (rwAt op p c.L).map (fun l => {c with L:=l})
  else (rwAt op p c.R).map (fun r => {c with R:=r})

theorem symRewrite_sound {left p op c d}
    (h : symRewrite left p op c=some d) (v : Env) : c.den v=d.den v := by
  cases left
  · cases hr : rwAt op p c.R with
    | none => simp [symRewrite,hr] at h
    | some r =>
      simp [symRewrite,hr] at h; subst d
      simp [SCfg.den,rwAt_sound hr v]
  · cases hl : rwAt op p c.L with
    | none => simp [symRewrite,hl] at h
    | some l =>
      simp [symRewrite,hl] at h; subst d
      simp [SCfg.den,rwAt_sound hl v]

inductive Ins
  | step
  | shift
  | rw (left : Bool) (p : Nat) (op : RW)
  | app (a b : Lin)
deriving Repr, DecidableEq

def symIns (i : Ins) (c : SCfg) : Option (SCfg × Lin) :=
  match i with
  | .step => (symStep c).map (fun d => (d,lc 1))
  | .shift => symShift c
  | .rw left p op => (symRewrite left p op c).map (fun d => (d,lc 0))
  | .app a b => symIter a b c

theorem symIns_sound {i c d k} (h : symIns i c=some (d,k)) (v : Env) :
    Run true (k.eval v) (c.den v) (d.den v) := by
  cases i with
  | step =>
    cases hs : symStep c with
    | none => simp [symIns,hs] at h
    | some e =>
      simp [symIns,hs] at h; rcases h with ⟨rfl,rfl⟩
      simp only [eval_const]
      exact .cons (symStep_sound hs v) (.nil _)
  | shift => exact symShift_sound h v
  | rw left p op =>
    cases hs : symRewrite left p op c with
    | none => simp [symIns,hs] at h
    | some e =>
      simp [symIns,hs] at h; rcases h with ⟨rfl,rfl⟩
      rw [eval_const,symRewrite_sound hs v]
      exact .nil _
  | app a b => exact symIter_sound h v

def symRun : List Ins → SCfg → Option (SCfg × Lin)
  | [],c => some (c,lc 0)
  | i::is,c => do
    let (d,k) ← symIns i c
    let (e,l) ← symRun is d
    return (e,k.add l)

theorem symRun_sound {is c d k} (h : symRun is c=some (d,k)) (v : Env) :
    Run true (k.eval v) (c.den v) (d.den v) := by
  induction is generalizing c d k with
  | nil =>
    simp [symRun] at h; rcases h with ⟨rfl,rfl⟩
    simp only [eval_const]; exact .nil _
  | cons i is ih =>
    cases hs : symIns i c with
    | none => simp [symRun,hs] at h
    | some p =>
      rcases p with ⟨e,k'⟩
      cases hr : symRun is e with
      | none => simp [symRun,hs,hr] at h
      | some p =>
        rcases p with ⟨f,l⟩
        simp [symRun,hs,hr] at h; rcases h with ⟨rfl,rfl⟩
        rw [eval_add]
        exact (symIns_sound hs v).trans (ih hr)

#print axioms symRun_sound
end BB6.Agent2F321Clock

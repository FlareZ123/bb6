import Agent16VariableSweep

namespace BB6Coverage.Agent31Pump.Auto.Multi
open BB6Coverage Agent31Pump Auto

/-- A primitive pop may inspect known literals, never an independent variable block. -/
def W.pop : W → Option (Bool × W)
  | .lit [] => some (false,.lit [])
  | .lit (a::xs) => some (a,.lit xs)
  | .periodic [] _ _ _ => none
  | .periodic (a::xs) b v s => some (a,.periodic xs b v s)

def W.push (xs : List Bool) : W → W
  | .lit ys => .lit (xs++ys)
  | .periodic pre b v s => .periodic (xs++pre) b v s

theorem W.pop_sound {w : W} {a : Bool} {r : W}
    (h : w.pop = some (a,r)) (env : Nat → Nat) :
    (w.eval env).headD false = a ∧ (w.eval env).tail = r.eval env := by
  cases w with
  | lit xs =>
    cases xs <;> simp [W.pop] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [W.eval]
  | periodic pre b v s =>
    cases pre <;> simp [W.pop] at h
              <;> obtain ⟨rfl,rfl⟩ := h <;> simp [W.eval]

theorem W.push_sound (xs : List Bool) (w : W) (env : Nat → Nat) :
    (w.push xs).eval env = xs ++ w.eval env := by
  cases w <;> simp [W.push,W.eval,List.append_assoc]

structure MZ where
  q : Fin 6
  l : W
  r : W
  deriving DecidableEq, Repr

def MZ.eval (z : MZ) (env : Nat → Nat) : Z0 := ⟨z.q,z.l.eval env,z.r.eval env⟩

def mstep (p : PartialMachine) (z : MZ) : Option MZ :=
  match z.l.pop with
  | none => none
  | some (a,l) =>
    match (p (z.q,a)).bind id with
    | none => none
    | some mv =>
      if mv.right then
        match z.r.pop with
        | none => none
        | some (b,r) => some ⟨mv.next,l.push [b,mv.write],r⟩
      else some ⟨mv.next,l,z.r.push [mv.write]⟩

theorem mstep_sound (p : PartialMachine) {z z' : MZ}
    (h : mstep p z = some z') (env : Nat → Nat) :
    step0 p (z.eval env) = some (z'.eval env) := by
  unfold mstep at h
  cases hl : z.l.pop with
  | none => simp [hl] at h
  | some pair =>
    rcases pair with ⟨a,l⟩
    simp only [hl] at h
    obtain ⟨ha,ht⟩ := W.pop_sound hl env
    cases hm : (p (z.q,a)).bind id with
    | none => simp [hm] at h
    | some mv =>
      simp only [hm] at h
      cases hd : mv.right
      · simp [hd] at h
        subst z'
        unfold step0 MZ.eval
        simp only [ha,hm,Option.map_some,move0,hd,ht,W.push_sound,List.singleton_append]
        rfl
      · simp [hd] at h
        cases hr : z.r.pop with
        | none => simp [hr] at h
        | some pair =>
          rcases pair with ⟨b,r⟩
          simp only [hr,Option.some.injEq] at h
          subst z'
          obtain ⟨hb,htr⟩ := W.pop_sound hr env
          unfold step0 MZ.eval
          simp only [ha,hm,Option.map_some,move0,hd,ite_true,ht,hb,htr,W.push_sound,List.cons_append,List.nil_append]

def msteps (p : PartialMachine) : Nat → MZ → Option MZ
  | 0,z => some z
  | n+1,z => (mstep p z).bind (msteps p n)

theorem msteps_sound (p : PartialMachine) (k : Nat) {z z' : MZ}
    (h : msteps p k z = some z') (env : Nat → Nat) :
    run0 p k (z.eval env) = some (z'.eval env) := by
  induction k generalizing z z' with
  | zero => simp [msteps] at h; subst z'; rfl
  | succ k ih =>
    simp only [msteps] at h
    cases hs : mstep p z with
    | none => simp [hs] at h
    | some t =>
      simp only [hs,Option.bind_some] at h
      simp only [run0,mstep_sound p hs env,Option.bind_some]
      exact ih h

/-- Independent exponent labels travel with the block; no equality between
    distinct labels is used by the checker. -/
inductive MAction where
  | steps (n : Nat)
  | right (lp rp I O : List Bool) (L R : W) (v k : Nat)
  | left (lp rp I O : List Bool) (L R : W) (v k : Nat)
  deriving DecidableEq, Repr

def MAction.exec (op : MAction) (p : PartialMachine) (z : MZ) : Option MZ :=
  match op with
  | .steps k => msteps p k z
  | .right lp rp I O L R v k =>
    if z.l = L.push lp ∧ z.r = .periodic rp I v R ∧
        knownRun p k ⟨z.q,lp,rp++I⟩ = some ⟨z.q,lp++O,rp⟩ then
      some ⟨z.q,.periodic lp O v L,R.push rp⟩
    else none
  | .left lp rp I O L R v k =>
    if z.l = .periodic lp I v L ∧ z.r = R.push rp ∧
        knownRun p k ⟨z.q,lp++I,rp⟩ = some ⟨z.q,lp,rp++O⟩ then
      some ⟨z.q,L.push lp,.periodic rp O v R⟩
    else none

def MAction.cost (op : MAction) (env : Nat → Nat) : Nat :=
  match op with
  | .steps k => k
  | .right _ _ _ _ _ _ v k => k * env v
  | .left _ _ _ _ _ _ v k => k * env v

theorem MAction.sound (p : PartialMachine) (op : MAction) {z z' : MZ}
    (h : op.exec p z = some z') (env : Nat → Nat) :
    run0 p (op.cost env) (z.eval env) = some (z'.eval env) := by
  cases op with
  | steps k => exact msteps_sound p k h env
  | right lp rp I O L R v k =>
    simp only [MAction.exec] at h
    split at h
    next hc =>
      simp only [Option.some.injEq] at h
      subst z'
      have one (L R : List Bool) : run0 p k ⟨z.q,lp++L,rp++I++R⟩ =
          some ⟨z.q,lp++O++L,rp++R⟩ := by
        simpa [extend] using knownRun_sound p k hc.2.2 L R
      simpa [MAction.cost,MZ.eval,W.eval,hc.1,hc.2.1,W.push_sound] using
        sweepR p z.q lp rp I O k one (env v) (L.eval env) (R.eval env)
    next => simp at h
  | left lp rp I O L R v k =>
    simp only [MAction.exec] at h
    split at h
    next hc =>
      simp only [Option.some.injEq] at h
      subst z'
      have one (L R : List Bool) : run0 p k ⟨z.q,lp++I++L,rp++R⟩ =
          some ⟨z.q,lp++L,rp++O++R⟩ := by
        simpa [extend] using knownRun_sound p k hc.2.2 L R
      simpa [MAction.cost,MZ.eval,W.eval,hc.1,hc.2.1,W.push_sound] using
        sweepL p z.q lp rp I O k one (env v) (L.eval env) (R.eval env)
    next => simp at h

def clock (a b c d k : Nat) (e : Nat → Nat) : Nat :=
  a*e 0 + b*e 1 + c*e 2 + d*e 3 + k

theorem clockJoin {p : PartialMachine} {e : Nat → Nat}
    {a b c d k A B C D K : Nat} {u v w : Z0}
    (h : run0 p (clock a b c d k e) u = some v)
    (g : run0 p (clock A B C D K e) v = some w) :
    run0 p (clock (a+A) (b+B) (c+C) (d+D) (k+K) e) u = some w := by
  simpa only [clock,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using join0 h g

#print axioms MAction.sound
#print axioms clockJoin
end BB6Coverage.Agent31Pump.Auto.Multi

import Agent46AutoPump

namespace BB6Coverage.Agent31Pump.Auto.Packed
open BB6Coverage Agent31Pump Auto

inductive Op where
  | steps (n : Nat)
  | right (prefixLen clock : Nat)
  | left (prefixLen clock : Nat)
  deriving Repr, DecidableEq

def Word.splitPrefix (w : Word) (n : Nat) : List Bool × Word :=
  match w with
  | .lit xs => (xs.take n, .lit (xs.drop n))
  | .periodic pre block post => (pre.take n, .periodic (pre.drop n) block post)

def resolve (p : PartialMachine) (z : PZ) (op : Op) : Option Action :=
  match op with
  | .steps _ => none
  | .right n k => do
    let .periodic rp I R := z.r | none
    let (lp,L) := Word.splitPrefix z.l n
    let t ← knownRun p k ⟨z.q,lp,rp++I⟩
    return .right lp rp I (t.l.drop lp.length) L R k
  | .left n k => do
    let .periodic lp I L := z.l | none
    let (rp,R) := Word.splitPrefix z.r n
    let t ← knownRun p k ⟨z.q,lp++I,rp⟩
    return .left lp rp I (t.r.drop rp.length) L R k

def execute (p : PartialMachine) (op : Op) (z : PZ) : Option Result :=
  match op with
  | .steps n => traceRun p (List.replicate n .step) z
  | .right n k => (resolve p z (.right n k)).bind (fun a => action p a z)
  | .left n k => (resolve p z (.left n k)).bind (fun a => action p a z)

theorem execute_sound (p : PartialMachine) (op : Op) {z : PZ} {r : Result}
    (h : execute p op z = some r) (n : Nat) :
    run0 p (r.a*n+r.b) (z.eval n) = some (r.z.eval n) := by
  cases op with
  | steps k => exact traceRun_sound p _ h n
  | right j k =>
    simp only [execute] at h
    cases ha : resolve p z (.right j k) with
    | none => simp [ha] at h
    | some a => exact action_sound p a (by simpa [ha] using h) n
  | left j k =>
    simp only [execute] at h
    cases ha : resolve p z (.left j k) with
    | none => simp [ha] at h
    | some a => exact action_sound p a (by simpa [ha] using h) n

def run (p : PartialMachine) : List Op → PZ → Option Result
  | [],z => some ⟨z,0,0⟩
  | op::ops,z => do
    let a ← execute p op z
    let b ← run p ops a.z
    return ⟨b.z,a.a+b.a,a.b+b.b⟩

theorem run_sound (p : PartialMachine) (ops : List Op) {z : PZ} {out : Result}
    (h : run p ops z = some out) (n : Nat) :
    run0 p (out.a*n+out.b) (z.eval n) = some (out.z.eval n) := by
  induction ops generalizing z out with
  | nil => simp [run] at h; subst out; simp [run0]
  | cons op ops ih =>
    simp only [run] at h
    cases ha : execute p op z with
    | none => simp [ha] at h
    | some a =>
      simp only [ha,Option.bind_some] at h
      cases hb : run p ops a.z with
      | none => simp [hb] at h
      | some b =>
        simp [hb] at h
        subst out
        have hh := join0 (execute_sound p op ha n) (ih hb)
        simpa [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

structure Cert where
  entry : Nat
  family : PZ
  increment : Nat
  ops : List Op
  a : Nat
  b : Nat
  deriving Repr, DecidableEq

def check (p : PartialMachine) (c : Cert) : Bool :=
  decide (0 < c.b ∧ run0 p c.entry ⟨0,[],[]⟩ = some (c.family.eval 0)) &&
  match run p c.ops c.family with
  | none => false
  | some out => decide (out.a=c.a ∧ out.b=c.b ∧ out.z.norm=(c.family.grow c.increment).norm)

theorem growth (p : PartialMachine) (c : Cert) (h : check p c = true) (n : Nat) :
    run0 p (c.a*n+c.b) (c.family.eval n) = some (c.family.eval (c.increment+n)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  cases hr : run p c.ops c.family with
  | none => simp [hr] at h
  | some out =>
    simp only [hr,decide_eq_true_eq] at h
    have hs := run_sound p c.ops hr n
    have hn := congrArg (fun z : PZ => z.eval n) h.2.2.2
    rw [PZ.norm_sound,PZ.norm_sound,PZ.grow_sound] at hn
    rw [h.2.1,h.2.2.1,hn] at hs
    exact hs

theorem first (p : PartialMachine) (c : Cert) (h : check p c = true) :
    run0 p c.entry ⟨0,[],[]⟩ = some (c.family.eval 0) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem positive (p : PartialMachine) (c : Cert) (h : check p c = true) : 0<c.b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem never (p : PartialMachine) (c : Cert) (h : check p c = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_growth p (fun k => c.family.eval (c.increment*k)) c.entry
    (fun k => c.a*(c.increment*k)+c.b) _ _ _ m hm
  · simpa using first p c h
  · intro k
    have hb := positive p c h
    omega
  · intro k
    simpa only [Nat.mul_succ,Nat.add_comm] using growth p c h (c.increment*k)

#print axioms never
end BB6Coverage.Agent31Pump.Auto.Packed

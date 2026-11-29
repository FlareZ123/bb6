import Agent16MultiPacked

namespace BB6Coverage.Agent31Pump.Auto.Multi
open BB6Coverage Agent31Pump Auto

/-- Each independent exponent can become a constant or a different
    independent exponent with a fixed nonnegative offset. -/
inductive Binding where
  | constant (k : Nat)
  | variable (v k : Nat)
  deriving DecidableEq, Repr

def Binding.eval (s : Binding) (e : Nat → Nat) : Nat :=
  match s with
  | .constant k => k
  | .variable v k => k + e v

def W.subst (w : W) (σ : Nat → Binding) : W :=
  match w with
  | .lit xs => .lit xs
  | .periodic p b v s =>
    match σ v with
    | .constant k => (s.subst σ).push (p ++ rep b k)
    | .variable u k => .periodic (p ++ rep b k) b u (s.subst σ)

theorem W.subst_sound (w : W) (σ : Nat → Binding) (e : Nat → Nat) :
    (w.subst σ).eval e = w.eval (fun v => (σ v).eval e) := by
  induction w with
  | lit xs => rfl
  | periodic p b v s ih =>
    cases h : σ v with
    | constant k =>
      simp only [W.subst,h,W.eval,W.push_sound,Binding.eval,ih,List.append_assoc]
    | «variable» u k =>
      simp only [W.subst,h,W.eval,Binding.eval,ih]
      rw [← rep_add]
      simp only [List.append_assoc]

/-- A finite symbolic normalization test implies an equality for every
    environment, including relabeling a growing reset counter. -/
theorem subst_eq (w t : W) (σ : Nat → Binding) (h : (w.subst σ).norm = t.norm)
    (e : Nat → Nat) :
    w.eval (fun v => (σ v).eval e) = t.eval e := by
  rw [← W.subst_sound w σ e]
  exact same _ _ h e

#print axioms subst_eq
end BB6Coverage.Agent31Pump.Auto.Multi

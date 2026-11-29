import F368GrammarWeighted
import F368GrammarRules
namespace F368.Grammar.Rise
open F368.TraceChecker (Rule)
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

/-- Exact successful evaluation trees, with the source grammar's marked
    buffer length retained. Absence of a derivation is not a halt verdict. -/
inductive Out : Scan → List Tok → List Tok → Prop
  | dZ : Out .D [] [.v]
  | dU : Out .D w g → Out .D (.u::w) (.v::g)
  | dV : Out .P w g → Out .D (.v::w) g
  | dB : Out .E w g → Out .D (.capB::w) (.v::g)
  | dC : Out .D (.c::w) (.u::w)
  | db : Out .D (.b::w) (.c::w)
  | eZ : Out .E [] [.v]
  | eU : Out .E w g → Out .E (.u::w) (.v::g)
  | eV : Out .E w g → Out .E (.v::w) (.v::g)
  | eB : Out .E (.capB::w) (.v::.c::w)
  | eC : Out (.M 0) w g → Out .E (.c::w) g
  | eb : Out .P w g → Out .E (.b::w) g
  | pZ : Out .P [] [.u,.capB]
  | pU : Out .P w g → Out .P (.u::w) (.u::g)
  | pV : Out .D w g → Out .P (.v::w) (.u::.v::g)
  | pB : Out .D w g → Out .P (.capB::w) (.u::.capB::g)
  | pb : Out .D w g → Out .P (.b::w) (.u::.b::g)
  | pC : Out .E w h → Out .D h g → bLead g = true →
      Out .P (.c::w) (addFour g)
  | mZ : Out (.M k) [] (List.replicate (k+2) Tok.v ++ [.c])
  | mU : Out (.M (k+1)) w g → Out (.M k) (.u::w) g
  | mV : Out (.M 0) w g → Out (.M k) (.v::w) (List.replicate (k+1) Tok.v ++ g)
  | mB : Out .P w h → Out .E h g → Out (.M k) (.capB::w) (List.replicate (k+1) Tok.v ++ g)
  | mb : Out .E w h → Out .E h g → Out (.M k) (.b::w) (List.replicate (k+1) Tok.v ++ g)

theorem out_weight (h : Out p w g) : weight g ≤ weight w + allowance p := by
  induction h <;> simp [weight, tokenWeight, allowance, weight_vs] at * <;> try omega
  case pC w h g he hd hb ihe ihd =>
    have hF := weight_addFour g hb
    omega

def Q (w : List Tok) : Prop := ∀ g, Out .D w g → weight g ≤ weight w
def H (w : List Tok) : Prop := Q w ∧ ∀ g, Out .P w g → weight g ≤ weight w

def FirstGood : List Tok → Prop
  | .u::w => FirstGood w
  | .v::w | .capB::w | .b::w => Q w
  | _ => False

theorem q_nil : Q [] := by
  intro g hg
  cases hg
  decide

theorem h_u {w : List Tok} : H (.u::w) ↔ H w := by
  constructor
  · intro h
    constructor
    · intro g hg
      have hh := h.1 _ (Out.dU hg)
      simpa [weight,tokenWeight] using hh
    · intro g hg
      have hh := h.2 _ (Out.pU hg)
      simpa [weight,tokenWeight] using hh
  · intro h
    constructor
    · intro g hg
      cases hg with
      | dU he => simpa [weight,tokenWeight] using h.1 _ he
    · intro g hg
      cases hg with
      | pU he => simpa [weight,tokenWeight] using h.2 _ he

theorem h_v {w : List Tok} : H (.v::w) ↔ H w := by
  constructor
  · intro h
    constructor
    · intro g hg
      have hh := h.2 _ (Out.pV hg)
      simpa [weight,tokenWeight] using hh
    · intro g hg
      have hh := h.1 _ (Out.dV hg)
      simpa [weight,tokenWeight] using hh
  · intro h
    constructor
    · intro g hg
      cases hg with
      | dV he => simpa [weight,tokenWeight] using h.2 _ he
    · intro g hg
      cases hg with
      | pV he => simpa [weight,tokenWeight] using h.1 _ he

theorem h_B {w : List Tok} (hq : Q w) : H (.capB::w) := by
  constructor
  · intro g hg
    cases hg with
    | dB he =>
      have h := out_weight he
      simp [weight,tokenWeight,allowance] at h ⊢
      omega
  · intro g hg
    cases hg with
    | pB he => simpa [weight,tokenWeight] using hq _ he

theorem h_b {w : List Tok} (hq : Q w) : H (.b::w) := by
  constructor
  · intro g hg
    cases hg
    simp [weight,tokenWeight]
  · intro g hg
    cases hg with
    | pb he => simpa [weight,tokenWeight] using hq _ he

theorem addFour_protected {w : List Tok} (hf : FirstGood w)
    (hr : weight (addFour w) = weight w + 1) :
    H (addFour w) ∧ FirstGood (addFour w) := by
  induction w with
  | nil => exact False.elim hf
  | cons x w ih =>
    cases x with
    | u =>
      have hh := ih hf (by simpa [addFour,weight,tokenWeight] using hr)
      exact ⟨h_u.mpr hh.1,hh.2⟩
    | v => exact ⟨h_u.mpr (h_B hf),hf⟩
    | capB => exact ⟨h_u.mpr (h_u.mpr (h_b hf)),hf⟩
    | c => exact False.elim hf
    | b => simp [addFour,weight,tokenWeight] at hr <;> omega

def RiseClaim (p : Scan) (w g : List Tok) : Prop :=
  match p with
  | .D | .P => weight g = weight w + 1 → H g ∧ FirstGood g
  | _ => True

theorem rise_protect (h : Out p w g) : RiseClaim p w g := by
  induction h with
  | dZ => simp [RiseClaim,weight,tokenWeight]
  | dU h ih =>
    intro hr
    have hh := ih (by simpa [weight,tokenWeight] using hr)
    exact ⟨h_v.mpr hh.1,hh.1.1⟩
  | dV h ih =>
    intro hr
    exact ih (by simpa [weight,tokenWeight] using hr)
  | dB h _ =>
    intro hr
    have hw := out_weight h
    simp [weight,tokenWeight,allowance] at hr hw
    omega
  | dC => simp [RiseClaim,weight,tokenWeight] <;> omega
  | db => simp [RiseClaim,weight,tokenWeight] <;> omega
  | eZ | eU | eV | eB | eC | eb => trivial
  | pZ =>
    intro _
    exact ⟨h_u.mpr (h_B q_nil),q_nil⟩
  | pU h ih =>
    intro hr
    have hh := ih (by simpa [weight,tokenWeight] using hr)
    exact ⟨h_u.mpr hh.1,hh.2⟩
  | pV h ih =>
    intro hr
    have hh := ih (by simpa [weight,tokenWeight] using hr)
    exact ⟨h_u.mpr (h_v.mpr hh.1),hh.1.1⟩
  | pB h ih =>
    intro hr
    have hh := ih (by simp [weight,tokenWeight] at hr ⊢; omega)
    exact ⟨h_u.mpr (h_B hh.1.1),hh.1.1⟩
  | pb h ih =>
    intro hr
    have hh := ih (by simp [weight,tokenWeight] at hr ⊢; omega)
    exact ⟨h_u.mpr (h_b hh.1.1),hh.1.1⟩
  | pC he hd hb _ ihd =>
    intro hr
    have h1 := out_weight he
    have h2 := out_weight hd
    have h3 := weight_addFour _ hb
    simp [weight,tokenWeight,allowance] at hr h1 h2
    have hh := ihd (by omega)
    exact addFour_protected hh.2 (by omega)
  | mZ | mU | mV | mB | mb => trivial

theorem weight_split (w : List Tok) : weight (splitBlocks w).2 = weight w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [splitBlocks,weight,tokenWeight,ih]

theorem h_split {w : List Tok} (h : H w) : H (splitBlocks w).2 := by
  induction w with
  | nil => exact h
  | cons x w ih =>
    cases x with
    | u => exact ih (h_u.mp h)
    | v => exact ih (h_v.mp h)
    | capB | c | b => exact h

theorem pair_bound {p q : Bool} {w g h : List Tok}
    (h1 : Out (scanPhase p) w g)
    (h2 : Out (scanPhase q) (splitBlocks g).2 h) : weight h ≤ weight w + 1 := by
  have hA := out_weight h1
  have hB := out_weight h2
  have hS := weight_split g
  cases p <;> cases q <;> simp [scanPhase,allowance] at h1 h2 hA hB
  all_goals
    by_cases hr : weight g = weight w+1
    · have hp := h_split ((rise_protect h1) hr).1
      first | have hh := hp.1 _ h2 | have hh := hp.2 _ h2
      omega
    · omega

/-- The proof-producing source evaluator emits successful trees in Out. -/
theorem evalCert_out {f : Nat} {p : Scan} {w : List Tok} {c : CertifiedReturn p w}
    (h : evalCert f p w = some c) : Out p w c.out := by
  induction f generalizing p w c with
  | zero => simp [evalCert] at h
  | succ f ih =>
    cases p <;> cases w
    all_goals try (rename_i x w; cases x)
    all_goals simp only [evalCert, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    all_goals try (subst c; first | exact Out.dZ | exact Out.eZ | exact Out.pZ | exact Out.mZ | exact Out.dC | exact Out.db | exact Out.eB)
    all_goals try (rcases h with ⟨a,ha,rfl⟩; first | exact Out.dU (ih ha) | exact Out.dV (ih ha) | exact Out.dB (ih ha) | exact Out.eU (ih ha) | exact Out.eV (ih ha) | exact Out.eC (ih ha) | exact Out.eb (ih ha) | exact Out.pU (ih ha) | exact Out.pV (ih ha) | exact Out.pB (ih ha) | exact Out.pb (ih ha) | exact Out.mU (ih ha) | exact Out.mV (ih ha))
    case succ.P.cons.c =>
      rcases h with ⟨a,ha,b,hb,hc⟩
      split at hc
      · rename_i hl
        simp only [Option.some.injEq] at hc
        subst c
        exact Out.pC (ih ha) (ih hb) hl
      · contradiction
    case succ.M.cons.capB =>
      rcases h with ⟨a,ha,b,hb,rfl⟩
      exact Out.mB (ih ha) (ih hb)
    case succ.M.cons.c => contradiction
    case succ.M.cons.b =>
      rcases h with ⟨a,ha,b,hb,rfl⟩
      exact Out.mb (ih ha) (ih hb)

theorem makeRule_out {f : Nat} {p : Bool} {s t : List Tok} {r : Rule}
    (h : makeRule f p s = some (r,t)) :
    ∃ g, Out (scanPhase p) s g ∧ (splitBlocks g).2 = t := by
  simp only [makeRule,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨c,hc,_,ht⟩ := h
  exact ⟨c.out,evalCert_out hc,ht⟩

/-- Directly on the accepted source proof-producing suffix evaluator,
    with arbitrary independent fuel bounds for the two returns. -/
theorem makeRule_pair_bound {f1 f2 : Nat} {p q : Bool} {s t u : List Tok} {r1 r2 : Rule}
    (h1 : makeRule f1 p s = some (r1,t))
    (h2 : makeRule f2 q t = some (r2,u)) : weight u ≤ weight s + 1 := by
  obtain ⟨g,hg,ht⟩ := makeRule_out h1
  obtain ⟨h,hh,hu⟩ := makeRule_out h2
  rw [← ht] at hh
  rw [← hu,weight_split]
  exact pair_bound hg hh

#print axioms rise_protect
#print axioms pair_bound
#print axioms evalCert_out
#print axioms makeRule_pair_bound
end F368.Grammar.Rise

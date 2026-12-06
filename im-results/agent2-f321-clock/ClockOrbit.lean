import ClockBound
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock
set_option maxHeartbeats 200000


def blankCfg : Cfg := ⟨0,true,[],[]⟩

-- A counter edge carries its complete ordinary primitive clock.
inductive Edge : Nat → Nat → Nat → Nat → Nat → Prop
  | high (r d : Nat) : Edge (r+d+2) d (highCost d) r (2*d+3)
  | equal (a : Nat) : Edge a a (equalCost a) (2*a+4) 1
  | far (a d : Nat) : a<d → 3*a+1≤d → Edge a d (farCost a d) (4*a+6) (d-3*a)
  | middle (a d : Nat) : a<d → d<3*a+1 →
    Edge a d (middleCost a d) (4*a+6) (if (d-a)%2=0 then 2 else 1)

theorem Edge.run {a d k a' d'} (h : Edge a d k a' d') : Run true k (H a d) (H a' d') := by
  cases h with
  | high => exact high_exact _ _
  | equal a => exact equal_exact a
  | far a d ha hd => exact far_exact a d ha hd
  | middle a d ha hd => exact middle_exact a d ha hd

theorem Edge.positive {a d k a' d'} (h : Edge a d k a' d') : 0<k := by
  cases h <;> simp [highCost,equalCost,farCost,middleCost] <;> omega

theorem Edge.budget {a d k a' d'} (h : Edge a d k a' d') :
    cube (rank a d)+2*k≤cube (rank a' d') := by
  cases h with
  | high => exact high_budget _ _
  | equal a => exact equal_budget a
  | far a d ha hd => exact far_budget a d hd
  | middle a d ha hd => exact middle_budget a d ha hd

theorem edge_or_terminal (a d : Nat) :
    a=d+1 ∨ ∃ k a' d', Edge a d k a' d' := by
  by_cases hh : a=d+1
  · exact Or.inl hh
  right
  by_cases h : d+2≤a
  · have he : a-d-2+d+2=a := by omega
    exact ⟨_,_,_,he ▸ Edge.high (a-d-2) d⟩
  by_cases he : a=d
  · subst d
    exact ⟨_,_,_,Edge.equal a⟩
  have ha : a<d := by omega
  by_cases hf : 3*a+1≤d
  · exact ⟨_,_,_,Edge.far a d ha hf⟩
  · exact ⟨_,_,_,Edge.middle a d ha (by omega)⟩

inductive Trace : Nat → Nat → Nat → Nat → Nat → Prop
  | nil (a d : Nat) : Trace a d 0 a d
  | cons {a d k a' d' m b e} :
    Edge a d k a' d' → Trace a' d' m b e → Trace a d (k+m) b e

theorem Trace.run {a d t b e} (h : Trace a d t b e) : Run true t (H a d) (H b e) := by
  induction h with
  | nil => exact .nil _
  | cons he ht ih => exact he.run.trans ih

theorem Trace.budget {a d t b e} (h : Trace a d t b e) :
    cube (rank a d)+2*t≤cube (rank b e) := by
  induction h with
  | nil => simp
  | cons he ht ih =>
    have hb := he.budget
    omega

-- Deterministic cancellation: a run can never pass the end of a halting run.
theorem cancel_halt {n m c d e} (h : Run true n c d) (hd : step true d=none)
    (g : Run true m c e) : m≤n ∧ Run true (n-m) e d := by
  induction h generalizing m e with
  | nil c =>
    cases g with
    | nil => exact ⟨Nat.le_refl _,.nil _⟩
    | cons hs hr => rw [hd] at hs; contradiction
  | @cons c c' d n hs hr ih =>
    cases g with
    | nil =>
      exact ⟨Nat.zero_le _,by simpa using Run.cons hs hr⟩
    | @cons _ e' e m hg gr =>
      have he : c'=e' := by rw [hs] at hg; exact Option.some.inj hg
      subst e'
      obtain ⟨hm,hrem⟩ := ih hd gr
      exact ⟨by omega,by simpa using hrem⟩

theorem same_halt_clock {n m c d e} (h : Run true n c d) (hd : step true d=none)
    (g : Run true m c e) (he : step true e=none) : n=m := by
  have h1 := (cancel_halt h hd g).1
  have h2 := (cancel_halt g he h).1
  omega

-- Every physical halt from a hub must reach a counter terminal, with an exact decomposition.
theorem halts_from_hub (n a d : Nat) (c : Cfg)
    (h : Run true n (H a d) c) (hc : step true c=none) :
    ∃ D t, Trace a d t (D+1) D ∧ n=t+haltCost D := by
  induction n using Nat.strongRecOn generalizing a d c with
  | ind n ih =>
    rcases edge_or_terminal a d with ht | ⟨k,a',d',he⟩
    · subst a
      exact ⟨d,0,.nil _ _,by simpa using same_halt_clock h hc (halt_exact d) (halt6_none 1 (1+2*d))⟩
    · obtain ⟨hk,hr⟩ := cancel_halt h hc he.run
      have hp := he.positive
      obtain ⟨D,t,ht,hclock⟩ := ih (n-k) (by omega) a' d' c hr hc
      exact ⟨D,k+t,.cons he ht,by omega⟩

def HaltsAt (n : Nat) : Prop :=
  ∃ c, Run true n blankCfg c ∧ step true c=none

theorem blank_halt_iff (n : Nat) : HaltsAt n ↔
    ∃ D t, Trace 1 1 t (D+1) D ∧ n=70+t+haltCost D := by
  constructor
  · rintro ⟨c,h,hc⟩
    obtain ⟨hn,hr⟩ := cancel_halt h hc blank_seed
    obtain ⟨D,t,ht,he⟩ := halts_from_hub (n-70) 1 1 c hr hc
    exact ⟨D,t,ht,by omega⟩
  · rintro ⟨D,t,ht,rfl⟩
    exact ⟨_,(blank_seed.trans ht.run).trans (halt_exact D),halt6_none 1 (1+2*D)⟩

-- Count the final missing-transition query as one additional step.
theorem terminal_score_bound {n D t : Nat}
    (ht : Trace 1 1 t (D+1) D) (hn : n=70+t+haltCost D) :
    2*(n+1)+203≤cube (2*D+7) := by
  have hb := ht.budget
  have he := halt_budget D
  have h0 : cube (rank 1 1)=343 := rfl
  have h1 : rank (D+1) D+1=2*D+7 := by unfold rank; omega
  rw [h0] at hb
  rw [h1] at he
  omega

theorem blank_halt_bounded_by_terminal {n : Nat} (h : HaltsAt n) :
    ∃ D t, Trace 1 1 t (D+1) D ∧ n=70+t+haltCost D ∧ 2*(n+1)+203≤cube (2*D+7) := by
  obtain ⟨D,t,ht,hn⟩ := (blank_halt_iff n).mp h
  exact ⟨D,t,ht,hn,terminal_score_bound ht hn⟩

#print axioms blank_halt_iff
#print axioms blank_halt_bounded_by_terminal
end BB6.Agent2F321Clock

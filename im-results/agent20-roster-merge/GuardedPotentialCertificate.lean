import GuardedCertificate
import GuardedPotential

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterGuarded
open BB6.Coverage BB6.RosterMacro
open BB6.RosterMerge (RelCfg literal root runR fastRun fastRun_eq Bounded)

def potential (c : GuardCertificate) : GuardPotential :=
  fun q p w => guardCode c q p w / 1024

def GuardPotentialRuleCheck (c : GuardCertificate) (q p : Fin 6) (w : List Bool) : Prop :=
  let a := guardCode c q p w / 32 % 32
  let b := guardCode c q p w % 32
  0<a ∧ 0<b ∧ PotentialOutcome (firstM c) (secondM c) (guard c) (potential c) c.radius q p w a b

instance (c : GuardCertificate) (q p : Fin 6) (w : List Bool) :
    Decidable (GuardPotentialRuleCheck c q p w) := by
  unfold GuardPotentialRuleCheck
  infer_instance

def GuardPotentialRulesCheck (c : GuardCertificate) : Prop :=
  ∀ q p : Fin 6, ∀ w ∈ words (2*c.radius+1), guard c q p w=true → GuardPotentialRuleCheck c q p w

instance (c : GuardCertificate) : Decidable (GuardPotentialRulesCheck c) := by
  unfold GuardPotentialRulesCheck
  infer_instance

theorem checked_potential_rules (c : GuardCertificate) (h : GuardPotentialRulesCheck c) :
    PotentialRules (firstM c) (secondM c) (guard c) (potential c) c.radius := by
  intro q p w hlen hg
  have hm := mem_words w
  rw [hlen] at hm
  exact ⟨guardCode c q p w / 32 % 32,guardCode c q p w % 32,h q p w hm hg⟩

def GuardPotentialRootCheck (c : GuardCertificate) (d₁ d₂ : Nat) : Prop :=
  match guardPrefix₁ c, guardPrefix₂ c with
  | some x,some y => x.l=y.l ∧ x.r=y.r ∧
      guard c x.q y.q (localWord c.radius (absolute x))=true ∧ c.a+d₁+potential c x.q y.q (localWord c.radius (absolute x))≤c.b+d₂
  | _,_ => False

instance (c : GuardCertificate) (d₁ d₂ : Nat) : Decidable (GuardPotentialRootCheck c d₁ d₂) := by
  unfold GuardPotentialRootCheck
  split <;> infer_instance

theorem potential_certificate_bound (c : GuardCertificate) (h : GuardPotentialRulesCheck c)
    (B d₁ d₂ : Nat) (hroot : GuardPotentialRootCheck c d₁ d₂)
    (hb : Bounded c.second B d₂) : Bounded c.first B d₁ := by
  unfold GuardPotentialRootCheck at hroot
  cases hx : guardPrefix₁ c <;> cases hy : guardPrefix₂ c <;> simp [hx,hy] at hroot
  case some.some x y =>
    have hx' : runR (firstM c) c.a (some (root 0))=some x := by
      simpa [guardPrefix₁,fastRun_eq] using hx
    have hy' : runR (secondM c) c.b (some (root 0))=some y := by
      simpa [guardPrefix₂,fastRun_eq] using hy
    rcases hroot with ⟨hl,hr,hg,hoff⟩
    intro n hn
    obtain ⟨k,hk,hcost⟩ := root_potential_clock (literal c.first) (literal c.second)
      c.flip₁ c.flip₂ (guard c) (potential c) c.radius (checked_potential_rules c h)
      c.a c.b x y hx' hy' hl hr hg n hn
    have hkb := hb k hk
    omega

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage

theorem potential_certificate_weighted_bound (c : GuardCertificate) (h : GuardPotentialRulesCheck c)
    (B d₁ d₂ : Nat) (hroot : GuardPotentialRootCheck c d₁ d₂)
    (hmax₁ : ∀ d ∈ delays (zeroNext (toAgent8Machine (literal c.first))) 0, d ≤ d₁)
    (hd₂ : d₂ ∈ delays (zeroNext (toAgent8Machine (literal c.second))) 0)
    (hb : WeightedBound B (toAgent8Machine (literal c.second))) :
    WeightedBound B (toAgent8Machine (literal c.first)) := by
  have hbounded : Bounded c.second B d₂ := by
    intro n hn
    cases n with
    | zero =>
      have hdead := hn.1
      simp [BB6.Coverage.run] at hdead
    | succ k =>
      have hk : HaltsAfter (toAgent8Machine (literal c.second)) k :=
        (halts_agree (literal c.second) k).mp hn
      have hscore := hb k d₂ hk hd₂
      omega
  have htarget := potential_certificate_bound c h B d₁ d₂ hroot hbounded
  intro k d hk hd
  have hhalt : HaltsAt (tick (literal c.first)) (k+1) :=
    (halts_agree (literal c.first) k).mpr hk
  have hscore := htarget (k+1) hhalt
  have hdelay := hmax₁ d hd
  omega

#print axioms potential_certificate_weighted_bound
end BB6.RosterGuarded

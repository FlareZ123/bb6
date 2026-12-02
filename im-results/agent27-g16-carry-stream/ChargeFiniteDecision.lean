import ChargeGrowth
import G16MassCompressed

namespace Agent27.G16.ChargeFiniteDecision
open Agent27.G16 G16MassWords G16MassBridge G16MassRoot G16MassFinite
open Agent27.G16.AppendCharge Agent27.G16.ChargeGrowth G16MassCompressed

theorem root_safe_downward (k K : Nat) (h : k≤K)
    (hs : ¬ HasSix (rootPrefix K)) : ¬ HasSix (rootPrefix k) := by
  apply (all_avoid_iff_no_hit _).mp
  intro d
  exact sixAvoid_of_pref d (root_prefix_le k K h) ((all_avoid_iff_no_hit _).mpr hs d)

theorem root_append_total_power (k : Nat) (hs : ¬ HasSix (rootPrefix k)) :
    HasSix (rootPrefix (k+1)) ↔ ∃ m,62+rootCharge k=2^m := by
  change HasSix (rootPrefix k++[62+2]) ↔ _
  rw [append_hasSix_iff_bounded_power _ _ (rootPrefix_good k) (by decide) hs]
  simp [rootCharge,total_eq_bounded _ (rootPrefix_good k) hs]

/-- Every finite horizon has an exact power-target characterization;
the arithmetic query can be evaluated without assuming previous safety. -/
theorem finite_root_iff_power (K : Nat) :
    ¬ HasSix (rootPrefix K) ↔ ∀ k<K,∀ m,62+rootCharge k≠2^m := by
  constructor
  · intro hs k hk m he
    have h0 := root_safe_downward k K (by omega) hs
    have h1 := root_safe_downward (k+1) K (by omega) hs
    exact h1 ((root_append_total_power k h0).mpr ⟨m,he⟩)
  · induction K with
    | zero => intro _; exact root_zero_safe
    | succ K ih =>
      intro h
      have h0 := ih (fun k hk m => h k (by omega) m)
      intro h1
      obtain ⟨m,hm⟩ := (root_append_total_power K h0).mp h1
      exact h K (by omega) m hm

theorem prefixSafe_iff_no_six (K : Nat) :
    prefixSafe (15+8*K) ↔ ¬ HasSix (rootPrefix K) := by
  rw [←all_avoid_iff_no_hit]
  have hb := prefixSafe_iff_bounded_six K
  have ha := all_sixAvoid_iff_bounded (rootPrefix K) (rootPrefix_good K)
  rw [rootPrefix_sum] at ha
  exact hb.trans ha.symm

theorem finite_source_iff_power (K : Nat) :
    prefixSafe (15+8*K) ↔ ∀ k<K,∀ m,62+rootCharge k≠2^m :=
  (prefixSafe_iff_no_six K).trans (finite_root_iff_power K)

theorem equality_bad_prefix (k m : Nat) (h : 62+rootCharge k=2^m) :
    ¬ prefixSafe (15+8*(k+1)) := by
  intro hs
  exact (finite_source_iff_power (k+1)).mp hs k (by omega) m h

theorem least_bad_row (n : Nat) (h : ¬ prefixSafe n) :
    ∃ i<n,prefixSafe i ∧ ¬ Safe (sourceOrbit i) := by
  induction n with
  | zero =>
    exfalso
    apply h
    intro i hi
    omega
  | succ n ih =>
    by_cases hn : prefixSafe n
    · refine ⟨n,by omega,hn,?_⟩
      intro hs
      exact h ((prefixSafe_step n).mpr ⟨hn,hs⟩)
    · obtain ⟨i,hi,hp,hs⟩ := ih hn
      exact ⟨i,by omega,hp,hs⟩

/-- ANY equality in the relaxed arithmetic map supplies a true source
hit before the corresponding power, even when it is not the first
equality and no prior prefix safety certificate is available. -/
theorem equality_early_hit (k m : Nat) (h : 62+rootCharge k=2^m) :
    ∃ i<2^m,prefixSafe i ∧ ¬ Safe (sourceOrbit i) := by
  obtain ⟨i,hi,hp,hs⟩ := least_bad_row _ (equality_bad_prefix k m h)
  have hb := root_target_bound k m h
  exact ⟨i,by omega,hp,hs⟩

/-- For weighted BB(6) classification it suffices to exclude only
sufficiently large exponents: any smaller equality gives a bounded
first source hit, instead of requiring an all-time nonhalting proof. -/
theorem eventual_power_dichotomy (M : Nat)
    (h : ∀ k m,M<m → 62+rootCharge k≠2^m) :
    (∀ n,Safe (sourceOrbit n)) ∨
      ∃ i<2^M,prefixSafe i ∧ ¬ Safe (sourceOrbit i) := by
  by_cases hs : ∀ n,Safe (sourceOrbit n)
  · exact Or.inl hs
  · have he : ∃ k m,62+rootCharge k=2^m := by
      by_cases hh : ∃ k m,62+rootCharge k=2^m
      · exact hh
      · exfalso
        apply hs
        apply global_iff_total_charge.mpr
        intro k m he
        exact hh ⟨k,m,he⟩
    obtain ⟨k,m,he⟩ := he
    have hm : m≤M := by
      by_cases hl : m≤M
      · exact hl
      · exact False.elim (h k m (by omega) he)
    obtain ⟨i,hi,hp,hn⟩ := equality_early_hit k m he
    have hpow : (2:Nat)^m≤2^M := Nat.pow_le_pow_right (by decide) hm
    exact Or.inr ⟨i,by omega,hp,hn⟩

#print axioms finite_source_iff_power
#print axioms equality_early_hit
#print axioms eventual_power_dichotomy
end Agent27.G16.ChargeFiniteDecision

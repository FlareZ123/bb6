import F368PhaseCylinder
namespace F368.ZeroPending
open PhaseCylinder (SamePhaseThrough phase_cylinder_unique phase_cylinder_sound)

/-- A finite successful pending-only suffix path with all-zero output prefixes. -/
inductive Path {S : Type} (T : SuffixRule S) : Nat → S → S → Nat → Prop where
  | nil (s : S) : Path T 0 s s 0
  | cons {n : Nat} {s t u : S} {m E : Nat} :
      T s true = some (t,List.replicate m false) →
      Path T n t u E → Path T (n+1) s u (m+E)

theorem zero_value (m : Nat) : polyValue 0 (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ,polyValue] using ih

theorem zero_phase : polyPhase 0 = true := by simp [polyPhase,polyParity_zero]

theorem zero_step {S : Type} {T : SuffixRule S} {s t : S} {m : Nat}
    (h : T s true = some (t,List.replicate m false)) :
    polyStep T 0 s = some ⟨0,t,m⟩ := by
  simp [polyStep,zero_phase,h,polyNumerator,polyDelta,divX_zero,zero_value]

theorem path_zero {S : Type} {T : SuffixRule S} {n E : Nat} {s t : S}
    (h : Path T n s t E) : polyAdvance T n 0 s = some ⟨0,t,E⟩ := by
  induction h with
  | nil => rfl
  | cons hr hp ih => simp [polyAdvance,zero_step hr,ih]

theorem path_prefix_zero {S : Type} {T : SuffixRule S} {n E : Nat} {s t : S}
    (h : Path T n s t E) : ∀ k ≤ n, ∃ a, polyAdvance T k 0 s = some a ∧ a.code = 0 := by
  induction h with
  | nil =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ⟨_,rfl,rfl⟩
  | @cons n s t u m E hr hp ih =>
    intro k hk
    cases k with
    | zero => exact ⟨_,rfl,rfl⟩
    | succ k =>
      obtain ⟨a,ha,hz⟩ := ih k (by omega)
      exact ⟨{a with exponent := m+a.exponent},by simp [polyAdvance,zero_step hr,ha],hz⟩

/-- Observed pending phases include the next decision after n successful calls;
    the last call need not itself succeed. -/
def PendingThrough {S : Type} (T : SuffixRule S) (n P : Nat) (s : S) : Prop :=
  ∀ k < n, ∃ a, polyAdvance T k P s = some a ∧ polyPhase a.code = true

/-- Every successful zero-output path gives the same zero cylinder,
    independent of suffix and shift lengths. -/
theorem pending_iff_zero_cylinder {S : Type} {T : SuffixRule S} {n E : Nat} {s t : S}
    (h : Path T n s t E) (P : Nat) :
    PendingThrough T (n+1) P s ↔ ∃ H, P = mulXPow (n+1) H := by
  constructor
  · intro hp
    have hs : SamePhaseThrough T (n+1) P 0 s := by
      intro k hk
      obtain ⟨a,ha,hpa⟩ := hp k hk
      obtain ⟨b,hb,hbz⟩ := path_prefix_zero h k (by omega)
      exact ⟨a,b,ha,hb,by rw [hpa,hbz,zero_phase]⟩
    obtain ⟨H,hH⟩ := phase_cylinder_unique T (n+1) P 0 s hs
    exact ⟨H,by simpa using hH⟩
  · intro hp
    have hdiv : ∃ H, 0 ^^^ P = mulXPow (n+1) H := by simpa using hp
    have hs := phase_cylinder_sound T (n+1) 0 P s hdiv (fun k hk =>
      let ⟨a,ha,_⟩ := path_prefix_zero h k (by omega)
      ⟨a,ha⟩)
    intro k hk
    obtain ⟨a,b,ha,hb,hab⟩ := hs k hk
    obtain ⟨c,hc,hcz⟩ := path_prefix_zero h k (by omega)
    have hac : a = c := Option.some.inj (ha.symm.trans hc)
    exact ⟨b,hb,by rw [← hab,hac,hcz,zero_phase]⟩

/-- Exact polynomial acceleration for a successful all-pending zero-output
    path. The quotient H is arbitrary, even beyond a finite valuation cap. -/
theorem advance_quotient {S : Type} {T : SuffixRule S} {n E : Nat} {s t : S}
    (h : Path T n s t E) (H : Nat) :
    polyAdvance T n (mulXPow n H) s = some ⟨H <<< E,t,E⟩ := by
  have ha := polyAdvance_perturb T n 0 0 H s
  simpa [path_zero h,mulXPow] using ha

/-- If the initial exact X-valuation is n, the accelerated pending
    block ends at a clean phase. -/
theorem advance_exact_valuation {S : Type} {T : SuffixRule S} {n E : Nat} {s t : S}
    (h : Path T n s t E) {H : Nat} (hH : polyParity H = true) :
    polyAdvance T n (mulXPow n H) s = some ⟨H <<< E,t,E⟩ ∧
    polyPhase (H <<< E) = false := by
  exact ⟨advance_quotient h H,by simp [polyPhase,polyParity_shift,hH]⟩

#print axioms pending_iff_zero_cylinder
#print axioms advance_quotient
#print axioms advance_exact_valuation
end F368.ZeroPending

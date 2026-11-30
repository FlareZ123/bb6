import MacroCertificate

namespace BB6.RosterMacro
open BB6.Coverage
open BB6.RosterMerge (RelCfg literal root runR RHalt source_halt_iff fastRun_eq halt_after_prefix)

/-- The potential certificate also certifies the unweighted synchronized
    dynamics. Forgetting potential loses clock domination, not halting equivalence. -/
theorem PotentialOutcome.localOutcome {m t : SimpleMachine} {R : Rel}
    {P : Potential} {radius : Nat} {q p : Fin 6} {w : List Bool} {a b : Nat}
    (h : PotentialOutcome m t R P radius q p w a b) :
    LocalOutcome m t R radius q p w a b := by
  unfold PotentialOutcome at h
  unfold LocalOutcome
  cases hx : winRun m a ⟨q,radius,w⟩ <;>
    cases hy : winRun t b ⟨p,radius,w⟩ <;> simp [hx,hy] at h ⊢
  case some.some x y =>
    cases x <;> cases y <;> simp at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem PotentialRules.toRules {m t : SimpleMachine} {R : Rel}
    {P : Potential} {radius limit : Nat}
    (h : PotentialRules m t R P radius limit) :
    Rules m t R radius limit limit := by
  intro q p hr w hw
  obtain ⟨a,b,ha,hb,hal,hbl,ho⟩ := h q p hr w hw
  refine ⟨a,b,ha,hb,hal,hbl,?_,ho.localOutcome⟩
  exact Nat.le_trans hal (by simpa using Nat.mul_le_mul_left limit (show 1 ≤ b by omega))

/-- A successful rooted prefix transports existential halting in both directions,
    irrespective of the prefix lengths or potential credit. -/
theorem rooted_halts_iff (m t : SimpleMachine) (R : Rel) (radius limit ratio : Nat)
    (rules : Rules m t R radius limit ratio)
    (a b : Nat) (x y : RelCfg)
    (hx : runR m a (some (root 0)) = some x)
    (hy : runR t b (some (root 0)) = some y)
    (hl : x.l=y.l) (hr : x.r=y.r) (hR : R x.q y.q=true) :
    (∃ n, RHalt m (some (root 0)) n) ↔ (∃ k, RHalt t (some (root 0)) k) := by
  have hh := macro_halts_iff m t R radius limit ratio rules
    (absolute x) (absolute y) (absolute_related R x y hl hr hR)
  constructor
  · rintro ⟨n,hn⟩
    have hlt : a < n := by
      by_cases h : a<n
      · exact h
      · have alive := RosterMerge.prefix_live m a n _ x hx (by omega)
        have dead := hn.1
        simp [alive] at dead
    have he : a+(n-a)=n := by omega
    have hn' := (halt_after_prefix m _ a x hx (n-a)).mp (he.symm ▸ hn)
    obtain ⟨k,hk⟩ := hh.mp ⟨n-a,(prepared_halt_iff m x _).mpr hn'⟩
    exact ⟨b+k,(halt_after_prefix t _ b y hy k).mpr ((prepared_halt_iff t y k).mp hk)⟩
  · rintro ⟨n,hn⟩
    have hlt : b < n := by
      by_cases h : b<n
      · exact h
      · have alive := RosterMerge.prefix_live t b n _ y hy (by omega)
        have dead := hn.1
        simp [alive] at dead
    have he : b+(n-b)=n := by omega
    have hn' := (halt_after_prefix t _ b y hy (n-b)).mp (he.symm ▸ hn)
    obtain ⟨k,hk⟩ := hh.mpr ⟨n-b,(prepared_halt_iff t y _).mpr hn'⟩
    exact ⟨a+k,(halt_after_prefix m _ a x hx k).mpr ((prepared_halt_iff m x k).mp hk)⟩

/-- This is stronger than the one-way weighted interface: every accepted
    potential certificate supports nonhalting propagation in either direction.
    No reverse bound at the same B is asserted. -/
theorem certificate_halts_iff (c : Certificate) (h : RulesCheck c)
    (d₁ d₂ : Nat) (hroot : RootCheck c d₁ d₂) :
    (∃ n, HaltsAt (tick (literal c.first)) n) ↔
    (∃ k, HaltsAt (tick (literal c.second)) k) := by
  unfold RootCheck at hroot
  cases hx : prefix₁ c <;> cases hy : prefix₂ c <;> simp [hx,hy] at hroot
  case some.some x y =>
    have hx' : runR (firstMachine c) c.a (some (root 0))=some x := by
      simpa [prefix₁,fastRun_eq] using hx
    have hy' : runR (secondMachine c) c.b (some (root 0))=some y := by
      simpa [prefix₂,fastRun_eq] using hy
    rcases hroot with ⟨hl,hr,hR,_⟩
    have hh := rooted_halts_iff (firstMachine c) (secondMachine c)
      (relation c) c.radius c.limit c.limit (checked_rules c h).toRules
      c.a c.b x y hx' hy' hl hr hR
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨k,hk⟩ := hh.mp ⟨n,(source_halt_iff _ _ id c.flip₁
        (reflected_conjugates (literal c.first) c.flip₁) n).mp hn⟩
      exact ⟨k,(source_halt_iff _ _ id c.flip₂
        (reflected_conjugates (literal c.second) c.flip₂) k).mpr hk⟩
    · rintro ⟨k,hk⟩
      obtain ⟨n,hn⟩ := hh.mpr ⟨k,(source_halt_iff _ _ id c.flip₂
        (reflected_conjugates (literal c.second) c.flip₂) k).mp hk⟩
      exact ⟨n,(source_halt_iff _ _ id c.flip₁
        (reflected_conjugates (literal c.first) c.flip₁) n).mpr hn⟩

#print axioms certificate_halts_iff
end BB6.RosterMacro

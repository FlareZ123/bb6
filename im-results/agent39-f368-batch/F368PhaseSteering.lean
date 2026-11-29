import F368PhaseCylinder

namespace F368.PhaseSteering
open F368 PhaseCylinder

/-- Finite sums of X^(a+j)H for j<k, with X=1+z. -/
inductive Band (H a : Nat) : Nat → Nat → Prop where
  | nil : Band H a 0 0
  | skip {k x} : Band H a k x → Band H a (k+1) x
  | flip {k x} : Band H a k x → Band H a (k+1) (x ^^^ mulXPow (a+k) H)

theorem phase_flip_odd (P H e : Nat) (h : polyParity H = true) :
    polyPhase (P ^^^ (H <<< e)) = !polyPhase P := by
  unfold polyPhase
  rw [polyParity_xor,polyParity_shift,h]
  cases polyParity P <;> rfl

/-- An odd-parity perturbation can prescribe the next phase while preserving
    the entire preceding successful phase history and suffix. -/
theorem set_phase {S : Type} (T : SuffixRule S) (n P H : Nat) (s : S)
    (a : PolyResult S) (h : polyAdvance T n P s = some a)
    (hu : polyParity H = true) (p : Bool) :
    ∃ y b, (y=0 ∨ y=mulXPow n H) ∧
      polyAdvance T n (P ^^^ y) s = some b ∧ b.suffix = a.suffix ∧
      polyPhase b.code = p ∧
      phaseWord T (n+1) (P ^^^ y) s = phaseWord T n P s ++ [p] := by
  by_cases hp : polyPhase a.code = p
  · refine ⟨0,a,Or.inl rfl,?_,rfl,hp,?_⟩
    · simpa using h
    · rw [Nat.xor_zero,phaseWord_snoc T h,hp]
  · let b := {a with code := a.code ^^^ (H <<< a.exponent)}
    have hb : polyAdvance T n (P ^^^ mulXPow n H) s = some b := by
      simpa [Nat.add_zero,mulXPow,h,b] using polyAdvance_perturb T n 0 P H s
    have hbp : polyPhase b.code = p := by
      dsimp [b]
      rw [phase_flip_odd _ _ _ hu]
      cases he : polyPhase a.code <;> cases p <;> simp_all
    refine ⟨mulXPow n H,b,Or.inr rfl,hb,rfl,hbp,?_⟩
    rw [phaseWord_snoc T hb,hbp]
    have hh := phaseWord_perturb T n 0 P H s
    simpa using congrArg (fun w => w ++ [p]) hh

/-- Every successful abstract continuation can be realized by a perturbation
    supported in a finite X-power band starting at n. -/
theorem steer_path {S : Type} (T : SuffixRule S) (n P H : Nat) (s : S)
    (a : PolyResult S) (h : polyAdvance T n P s = some a)
    (hu : polyParity H = true) {w : List Bool} {t : S}
    (hp : SuffixPath T a.suffix w t) :
    ∃ x b, Band H n w.length x ∧
      polyAdvance T (n+w.length) (P ^^^ x) s = some b ∧ b.suffix=t ∧
      phaseWord T (n+w.length) (P ^^^ x) s = phaseWord T n P s ++ w := by
  induction hp with
  | nil => exact ⟨0,a,Band.nil,by simpa using h,rfl,by simp⟩
  | @snoc w t u v p hp ht ih =>
    obtain ⟨x,b,hx,hb,hbt,hw⟩ := ih
    obtain ⟨y,c,hy,hc,hct,hcp,hcw⟩ := set_phase T (n+w.length) (P ^^^ x) H s b hb hu p
    have hxy : Band H n (w.length+1) (x ^^^ y) := by
      rcases hy with rfl | rfl
      · simpa using Band.skip hx
      · exact Band.flip hx
    have hstep : polyStep T c.code c.suffix = some
        ⟨(divX (polyNumerator c.code) <<< v.length) ^^^ polyValue 0 v,u,v.length+polyDelta c.code⟩ := by
      simp [polyStep,hct,hbt,hcp,ht]
    have hn := polyAdvance_snoc T hc hstep
    refine ⟨x ^^^ y,⟨(divX (polyNumerator c.code) <<< v.length) ^^^ polyValue 0 v,u,c.exponent+(v.length+polyDelta c.code)⟩,?_,?_,rfl,?_⟩
    · simpa using hxy
    · simpa [Nat.xor_assoc,List.length_append,Nat.add_assoc] using hn
    · simpa [Nat.xor_assoc,List.length_append,Nat.add_assoc,hw,List.append_assoc] using hcw

/-- The same steering construction can realize a prescribed fatal continuation. -/
theorem steer_fail {S : Type} (T : SuffixRule S) (n P H : Nat) (s : S)
    (a : PolyResult S) (h : polyAdvance T n P s = some a)
    (hu : polyParity H = true) {w : List Bool} {t : S}
    (hp : SuffixPath T a.suffix w t) (p : Bool) (hf : T t p = none) :
    ∃ x, Band H n (w.length+1) x ∧
      polyAdvance T (n+w.length+1) (P ^^^ x) s = none ∧
      phaseWord T (n+w.length+1) (P ^^^ x) s = phaseWord T n P s ++ w ++ [p] := by
  obtain ⟨x,b,hx,hb,hbt,hw⟩ := steer_path T n P H s a h hu hp
  obtain ⟨y,c,hy,hc,hct,hcp,hcw⟩ := set_phase T (n+w.length) (P ^^^ x) H s b hb hu p
  have hxy : Band H n (w.length+1) (x ^^^ y) := by
    rcases hy with rfl | rfl
    · simpa using Band.skip hx
    · exact Band.flip hx
  have hstep : polyStep T c.code c.suffix = none := by
    simp [polyStep,hct,hbt,hcp,hf]
  exact ⟨x ^^^ y,hxy,by simpa [Nat.xor_assoc] using polyAdvance_snoc_fail T hc hstep,
    by simpa [Nat.xor_assoc,hw] using hcw⟩

/-- Coefficient encoding of a polynomial of degree < b+n. -/
theorem mulXPow_bound (H b n : Nat) (h : H < 2^b) :
    mulXPow n H < 2^(b+n) := by
  induction n with
  | zero => simpa [mulXPow] using h
  | succ n ih =>
    rw [mulXPow,mulX]
    apply Nat.xor_lt_two_pow
    · rw [show b+(n+1)=b+n+1 by omega,Nat.pow_succ]
      omega
    · rw [show b+(n+1)=b+n+1 by omega,Nat.pow_succ,Nat.shiftLeft_eq]
      omega

/-- A conservative upper bound on the highest modified coefficient. -/
theorem Band.bound {H a k x b : Nat} (hx : Band H a k x) (h : H < 2^b) :
    x < 2^(b+a+k) := by
  induction hx with
  | nil => exact Nat.pow_pos (by decide)
  | @skip k x hx ih =>
    rw [show b+a+(k+1)=b+a+k+1 by omega,Nat.pow_succ]
    omega
  | @flip k x hx ih =>
    have hm := mulXPow_bound H b (a+k) h
    rw [← Nat.add_assoc] at hm
    apply Nat.xor_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))

/-- The band perturbation is divisible by X^a. -/
theorem Band.divX {H a k x : Nat} (hx : Band H a k x) :
    ∃ y, x = mulXPow a y := by
  induction hx with
  | nil =>
    refine ⟨0,?_⟩
    induction a with
    | zero => rfl
    | succ a ih => simp [mulXPow,← ih,mulX]
  | skip hx ih => exact ih
  | @flip k x hx ih =>
    obtain ⟨y,rfl⟩ := ih
    exact ⟨y ^^^ mulXPow k H,by rw [mulXPow_add,mulXPow_xor]⟩

/-- The perturbation can also leave an arbitrary low z-coefficient window unchanged. -/
theorem Band.shift {H l a k x : Nat} (hx : Band (H <<< l) a k x) :
    ∃ y, x = y <<< l := by
  induction hx with
  | nil => exact ⟨0,by simp⟩
  | skip hx ih => exact ih
  | @flip k x hx ih =>
    obtain ⟨y,rfl⟩ := ih
    exact ⟨y ^^^ mulXPow (a+k) H,by rw [mulXPow_shift,Nat.shiftLeft_xor_distrib]⟩

theorem Band.high_bits {H a k x b : Nat} (hx : Band H a k x) (h : H < 2^b)
    (P i : Nat) (hi : b+a+k ≤ i) : (P ^^^ x).testBit i = P.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (hx.bound h) (Nat.pow_le_pow_right (by decide) hi)),Bool.xor_false]

theorem Band.low_bits {H l a k x : Nat} (hx : Band (H <<< l) a k x)
    (P i : Nat) (hi : i < l) : (P ^^^ x).testBit i = P.testBit i := by
  obtain ⟨y,rfl⟩ := hx.shift
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
  simp [show ¬ i ≥ l by omega]

/-- Simultaneous preservation of an arbitrary low coefficient window,
    high coefficient tail, and an initial phase history, while forcing failure. -/
theorem steer_fail_windows {S : Type} (T : SuffixRule S) (n P H l b : Nat) (s : S)
    (a : PolyResult S) (h : polyAdvance T n P s = some a)
    (hu : polyParity H = true) (hb : H <<< l < 2^b)
    {w : List Bool} {t : S} (hp : SuffixPath T a.suffix w t) (p : Bool)
    (hf : T t p = none) :
    ∃ x, Band (H <<< l) n (w.length+1) x ∧
      polyAdvance T (n+w.length+1) (P ^^^ x) s = none ∧
      phaseWord T (n+w.length+1) (P ^^^ x) s = phaseWord T n P s ++ w ++ [p] ∧
      (∀ i, i < l → (P ^^^ x).testBit i = P.testBit i) ∧
      (∀ i, b+n+w.length+1 ≤ i → (P ^^^ x).testBit i = P.testBit i) := by
  obtain ⟨x,hx,ha,hw⟩ := steer_fail T n P (H <<< l) s a h
    (by simpa [polyParity_shift] using hu) hp p hf
  refine ⟨x,hx,ha,hw,fun i hi => hx.low_bits P i hi,fun i hi => ?_⟩
  exact hx.high_bits hb P i (by omega)

#print axioms set_phase
#print axioms steer_path
#print axioms steer_fail
#print axioms Band.bound
#print axioms Band.divX
#print axioms Band.high_bits
#print axioms Band.low_bits
#print axioms steer_fail_windows
end F368.PhaseSteering

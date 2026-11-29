import F368PolyDynamics
namespace F368
namespace PhaseCylinder

/-- The phase word includes the first failing phase, if any. -/
def phaseWord {S : Type} (T : SuffixRule S) : Nat → Nat → S → List Bool
  | 0,_,_ => []
  | n+1,P,s => polyPhase P ::
      match polyStep T P s with
      | none => []
      | some a => phaseWord T n a.code a.suffix

theorem phaseWord_perturb {S : Type} (T : SuffixRule S) (n k P H : Nat) (s : S) :
    phaseWord T n (P ^^^ mulXPow (n+k) H) s = phaseWord T n P s := by
  induction n generalizing P H s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add,phaseWord,phaseWord,polyPhase_perturb,polyStep_perturb]
    cases h : polyStep T P s with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      rw [ih]

theorem phaseWord_snoc {S : Type} (T : SuffixRule S) {n P : Nat} {s : S} {a : PolyResult S}
    (h : polyAdvance T n P s = some a) :
    phaseWord T (n+1) P s = phaseWord T n P s ++ [polyPhase a.code] := by
  induction n generalizing P s a with
  | zero =>
    simp [polyAdvance] at h
    subst a
    simp [phaseWord]
    cases polyStep T P s <;> rfl
  | succ n ih =>
    cases hs : polyStep T P s with
    | none => simp [polyAdvance,hs] at h
    | some b =>
      cases ht : polyAdvance T n b.code b.suffix with
      | none => simp [polyAdvance,hs,ht] at h
      | some c =>
        simp [polyAdvance,hs,ht] at h
        subst a
        calc
          phaseWord T (n+1+1) P s = polyPhase P :: phaseWord T (n+1) b.code b.suffix := by rw [phaseWord,hs]
          _ = polyPhase P :: (phaseWord T n b.code b.suffix ++ [polyPhase c.code]) := by rw [ih ht]
          _ = phaseWord T (n+1) P s ++ [polyPhase c.code] := by rw [phaseWord,hs]; rfl

theorem phase_flip (P e : Nat) : polyPhase (P ^^^ (1 <<< e)) = !polyPhase P := by
  unfold polyPhase
  rw [polyParity_xor,polyParity_shift]
  have h : polyParity 1 = true := by exact polyParity_bit true
  rw [h]
  cases polyParity P <;> rfl

/-- Changing the coefficient of X^n preserves the first n successful
    phases and all their suffixes, while flipping precisely the next phase. -/
theorem phase_flip_at {S : Type} (T : SuffixRule S) {n P : Nat} {s : S} {a : PolyResult S}
    (h : polyAdvance T n P s = some a) :
    let Q := P ^^^ mulXPow n 1
    polyAdvance T n Q s = some {a with code := a.code ^^^ (1 <<< a.exponent)} ∧
    phaseWord T (n+1) Q s = phaseWord T n P s ++ [!polyPhase a.code] := by
  have hQ := polyAdvance_perturb T n 0 P 1 s
  simp only [Nat.add_zero,mulXPow,h,Option.map_some] at hQ
  dsimp only
  refine ⟨hQ,?_⟩
  rw [phaseWord_snoc T hQ,phase_flip]
  have hp := phaseWord_perturb T n 0 P 1 s
  simp only [Nat.add_zero] at hp
  rw [hp]

/-- Phase histories that are successful as abstract suffix paths. -/
inductive SuffixPath {S : Type} (T : SuffixRule S) (s : S) : List Bool → S → Prop where
  | nil : SuffixPath T s [] s
  | snoc {w : List Bool} {t u : S} {v : List Bool} {p : Bool} :
      SuffixPath T s w t → T t p = some (u,v) → SuffixPath T s (w++[p]) u

theorem polyAdvance_snoc {S : Type} (T : SuffixRule S) {n P : Nat} {s : S} {a b : PolyResult S}
    (h : polyAdvance T n P s = some a) (hb : polyStep T a.code a.suffix = some b) :
    polyAdvance T (n+1) P s = some {b with exponent := a.exponent+b.exponent} := by
  induction n generalizing P s a b with
  | zero =>
    simp [polyAdvance] at h
    subst a
    simp [polyAdvance,hb]
  | succ n ih =>
    cases hs : polyStep T P s with
    | none => simp [polyAdvance,hs] at h
    | some c =>
      cases ht : polyAdvance T n c.code c.suffix with
      | none => simp [polyAdvance,hs,ht] at h
      | some d =>
        simp [polyAdvance,hs,ht] at h
        subst a
        have h' := ih ht hb
        rw [polyAdvance,hs]
        simp only [Option.bind_some,h',Option.map_some,Nat.add_assoc]

/-- Every abstract successful suffix path is realizable by a polynomial code.
    The induction inserts one X-adic coefficient per phase. -/
theorem realize {S : Type} {T : SuffixRule S} {s t : S} {w : List Bool}
    (h : SuffixPath T s w t) :
    ∃ P a, polyAdvance T w.length P s = some a ∧ a.suffix = t ∧ phaseWord T w.length P s = w := by
  induction h with
  | nil => exact ⟨0,⟨0,s,0⟩,rfl,rfl,rfl⟩
  | @snoc w t u v p h ht ih =>
    obtain ⟨P,a,ha,hs,hw⟩ := ih
    have hP : ∃ Q b, polyAdvance T w.length Q s = some b ∧ b.suffix = t ∧
        polyPhase b.code = p ∧ phaseWord T (w.length+1) Q s = w++[p] := by
      by_cases hp : polyPhase a.code = p
      · exact ⟨P,a,ha,hs,hp,by rw [phaseWord_snoc T ha,hw,hp]⟩
      · have hflip := phase_flip_at T ha
        dsimp only at hflip
        have hp' : (!polyPhase a.code) = p := by cases hphase : polyPhase a.code <;> cases p <;> simp_all
        exact ⟨P ^^^ mulXPow w.length 1, {a with code := a.code ^^^ (1 <<< a.exponent)},
          hflip.1, hs, by rw [phase_flip,hp'], by rw [hflip.2,hw,hp']⟩
    obtain ⟨Q,b,hQ,hs',hp,hword⟩ := hP
    have hstep : polyStep T b.code b.suffix = some
        ⟨(divX (polyNumerator b.code) <<< v.length) ^^^ polyValue 0 v,u,v.length+polyDelta b.code⟩ := by
      simp [polyStep,hs',hp,ht]
    refine ⟨Q,⟨(divX (polyNumerator b.code) <<< v.length) ^^^ polyValue 0 v,u,b.exponent+(v.length+polyDelta b.code)⟩,?_,rfl,?_⟩
    · simpa only [List.length_append,List.length_singleton] using polyAdvance_snoc T hQ hstep
    · simpa only [List.length_append,List.length_singleton] using hword

theorem polyAdvance_snoc_fail {S : Type} (T : SuffixRule S) {n P : Nat} {s : S} {a : PolyResult S}
    (h : polyAdvance T n P s = some a) (ha : polyStep T a.code a.suffix = none) :
    polyAdvance T (n+1) P s = none := by
  induction n generalizing P s a with
  | zero => simp [polyAdvance] at h; subst a; simp [polyAdvance,ha]
  | succ n ih =>
    cases hs : polyStep T P s with
    | none => simp [polyAdvance,hs] at h
    | some b =>
      cases ht : polyAdvance T n b.code b.suffix with
      | none => simp [polyAdvance,hs,ht] at h
      | some c =>
        simp [polyAdvance,hs,ht] at h
        subst a
        have h' := ih ht ha
        rw [polyAdvance,hs]
        simp only [Option.bind_some,h',Option.map_none]

/-- If an abstract suffix path reaches a failing phase, some prepared
    polynomial produces exactly that path and then fails. -/
theorem realize_failure {S : Type} {T : SuffixRule S} {s t : S} {w : List Bool} {p : Bool}
    (h : SuffixPath T s w t) (hf : T t p = none) :
    ∃ P, polyAdvance T (w.length+1) P s = none ∧ phaseWord T (w.length+1) P s = w++[p] := by
  obtain ⟨P,a,ha,hs,hw⟩ := realize h
  have hP : ∃ Q b, polyAdvance T w.length Q s = some b ∧ b.suffix = t ∧
      polyPhase b.code = p ∧ phaseWord T (w.length+1) Q s = w++[p] := by
    by_cases hp : polyPhase a.code = p
    · exact ⟨P,a,ha,hs,hp,by rw [phaseWord_snoc T ha,hw,hp]⟩
    · have hflip := phase_flip_at T ha
      dsimp only at hflip
      have hp' : (!polyPhase a.code) = p := by cases hphase : polyPhase a.code <;> cases p <;> simp_all
      exact ⟨P ^^^ mulXPow w.length 1, {a with code := a.code ^^^ (1 <<< a.exponent)},
        hflip.1, hs, by rw [phase_flip,hp'], by rw [hflip.2,hw,hp']⟩
  obtain ⟨Q,b,hQ,hs',hp,hword⟩ := hP
  have hstep : polyStep T b.code b.suffix = none := by simp [polyStep,hs',hp,hf]
  refine ⟨Q,?_,hword⟩
  exact polyAdvance_snoc_fail T hQ hstep

/-- Equality of each observed phase, including a possible final failure.
    The first n-1 transitions must succeed in both runs. -/
def SamePhaseThrough {S : Type} (T : SuffixRule S) (n P Q : Nat) (s : S) : Prop :=
  ∀ k, k < n → ∃ a b, polyAdvance T k P s = some a ∧
    polyAdvance T k Q s = some b ∧ polyPhase a.code = polyPhase b.code

/-- The observed phase prefix determines a unique residue modulo X^n.
    This is the converse to the perturbation identity. -/
theorem phase_cylinder_unique {S : Type} (T : SuffixRule S) (n P Q : Nat) (s : S)
    (h : SamePhaseThrough T n P Q s) : ∃ H, P ^^^ Q = mulXPow n H := by
  induction n with
  | zero => exact ⟨P ^^^ Q,rfl⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨a,b,ha,hb,hphase⟩ := h n (by omega)
    have hQ : Q = P ^^^ mulXPow n H := by rw [← hH,xor_cancel_left]
    have hp := polyAdvance_perturb T n 0 P H s
    simp only [Nat.add_zero,mulXPow,← hQ,ha,hb,Option.map_some] at hp
    have hc : b.code = a.code ^^^ (H <<< a.exponent) := congrArg PolyResult.code (Option.some.inj hp)
    have hpar : polyParity H = false := by
      unfold polyPhase at hphase
      rw [hc,polyParity_xor,polyParity_shift] at hphase
      cases ha' : polyParity a.code <;> cases hH' : polyParity H <;> simp_all
    have hdiv := mulX_divX H
    rw [hpar] at hdiv
    simp only [Bool.toNat_false,Nat.xor_zero] at hdiv
    refine ⟨divX H,?_⟩
    calc
      P ^^^ Q = mulXPow n H := hH
      _ = mulXPow n (mulX (divX H)) := congrArg (mulXPow n) hdiv.symm
      _ = mulXPow (n+1) (divX H) := by rw [mulXPow_add]; rfl

/-- Conversely, the cylinder determines all observed phases as long as
    the first n-1 transitions are defined. -/
theorem phase_cylinder_sound {S : Type} (T : SuffixRule S) (n P Q : Nat) (s : S)
    (h : ∃ H, P ^^^ Q = mulXPow n H)
    (hrun : ∀ k, k < n → ∃ a, polyAdvance T k P s = some a) :
    SamePhaseThrough T n P Q s := by
  obtain ⟨H,hH⟩ := h
  intro k hk
  obtain ⟨a,ha⟩ := hrun k hk
  have hn : n = k+(n-k) := by omega
  have hQ : Q = P ^^^ mulXPow n H := by rw [← hH,xor_cancel_left]
  have hp := polyAdvance_perturb T k (n-k) P H s
  rw [← hn,← hQ,ha] at hp
  refine ⟨a,{a with code := a.code ^^^ mulXPow (n-k) (H <<< a.exponent)},ha,hp,?_⟩
  have he : n-k=(n-k-1)+1 := by omega
  change polyPhase a.code = polyPhase (a.code ^^^ mulXPow (n-k) (H <<< a.exponent))
  rw [he,polyPhase_perturb]

theorem mulXPow_zero (n : Nat) : mulXPow n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mulXPow,ih,mulX]

theorem mulXPow_nonzero (n P : Nat) (h : P ≠ 0) : mulXPow n P ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro hz
    change mulX (mulXPow n P) = 0 at hz
    have h0 : mulX 0 = 0 := rfl
    exact ih (mulX_injective (hz.trans h0.symm))

/-- A failing abstract phase itinerary always has a nonzero polynomial
    representative, so the artificial zero polynomial is unnecessary. -/
theorem realize_failure_nonzero {S : Type} {T : SuffixRule S} {s t : S} {w : List Bool} {p : Bool}
    (h : SuffixPath T s w t) (hf : T t p = none) :
    ∃ P, P ≠ 0 ∧ polyAdvance T (w.length+1) P s = none ∧ phaseWord T (w.length+1) P s = w++[p] := by
  obtain ⟨P,hP,hw⟩ := realize_failure h hf
  by_cases hz : P = 0
  · subst P
    let n := w.length+1
    change polyAdvance T n 0 s = none at hP
    change phaseWord T n 0 s = w++[p] at hw
    have h' := polyAdvance_perturb T n 0 0 1 s
    simp only [Nat.add_zero,Nat.zero_xor,hP,Option.map_none] at h'
    have hw' := phaseWord_perturb T n 0 0 1 s
    simp only [Nat.add_zero,Nat.zero_xor] at hw'
    refine ⟨mulXPow n 1,mulXPow_nonzero n 1 (by decide),h',hw'.trans hw⟩
  · exact ⟨P,hz,hP,hw⟩

#print axioms phase_cylinder_unique
#print axioms phase_cylinder_sound
#print axioms realize_failure_nonzero
#print axioms phaseWord_perturb
#print axioms phase_flip_at
#print axioms realize
#print axioms realize_failure
end PhaseCylinder
end F368

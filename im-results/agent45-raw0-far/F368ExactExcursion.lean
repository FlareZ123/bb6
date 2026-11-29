import F368ValuationBridge
namespace F368.ExactExcursion
open ValuationBridge

def ExactVal (k P : Nat) : Prop := Divisible k P ∧ ¬ Divisible (k+1) P

def ExactSafe {S : Type} (C : List S) (T : SuffixRule S) : Nat → S → Prop
  | 0,s => ∃ t v, T s false = some (t,v) ∧ t ∈ C
  | k+1,s => ∃ t v, T s true = some (t,v) ∧ (∀ b ∈ v, b = false) ∧ ExactSafe C T k t

theorem exact_zero_phase {P : Nat} (h : ExactVal 0 P) : polyPhase P = false := by
  cases hp : polyPhase P with
  | false => rfl
  | true => exact False.elim (h.2 (phase_divisible P hp))

theorem exact_pending {P k : Nat} (m : Nat) (h : ExactVal (k+1) P) :
    polyPhase P = true ∧ ExactVal k (divX P <<< m) := by
  obtain ⟨⟨H,hP⟩,hn⟩ := h
  have hpar : polyParity P = false := by rw [hP,mulXPow,polyParity_mulX]
  have hq : divX P = mulXPow k H := by rw [hP,mulXPow,divX_mulX]
  refine ⟨by simp [polyPhase,hpar],⟨H <<< m,by rw [hq,mulXPow_shift]⟩,?_⟩
  intro hd
  obtain ⟨G,hG⟩ := shift_cancel _ _ _ hd
  apply hn
  exact ⟨G,by rw [mulXPow,← hG,mulX_divX,hpar]; simp⟩

def RootAdmissible {S : Type} (C : List S) (T : SuffixRule S) (P0 : Nat) (s0 : S)
    (allowed : S → Nat → Prop) : Prop :=
  ∀ P s, Orbit T P0 s0 P s 0 → s ∈ C → ∃ k, ExactVal k P ∧ allowed s k

theorem orbit_exact_invariant {S : Type} {C : List S} {T : SuffixRule S}
    {P0 : Nat} {s0 : S} {allowed : S → Nat → Prop}
    (H : ∀ s ∈ C, ∀ k, allowed s k → ExactSafe C T k s)
    (h0 : s0 ∈ C) (B : RootAdmissible C T P0 s0 allowed)
    {P s r} (h : Orbit T P0 s0 P s r) :
    ∃ k, ExactVal k P ∧ ExactSafe C T k s := by
  induction h with
  | start =>
    obtain ⟨k,hv,ha⟩ := B P0 s0 Orbit.start h0
    exact ⟨k,hv,H s0 h0 k ha⟩
  | @advance P s r a hprev hpoly ih =>
    obtain ⟨k,hv,hs⟩ := ih
    cases k with
    | zero =>
      have hp := exact_zero_phase hv
      obtain ⟨t,v,ht,hm⟩ := hs
      have ho : Orbit T P0 s0 a.code a.suffix 0 := by
        simpa [hp] using Orbit.advance hprev hpoly
      simp only [polyStep,hp,ht,Option.map_some,Option.some.injEq] at hpoly
      subst a
      obtain ⟨k,hv',ha⟩ := B _ t ho hm
      exact ⟨k,hv',H t hm k ha⟩
    | succ k =>
      obtain ⟨t,v,ht,hz,hs'⟩ := hs
      obtain ⟨hp,hv'⟩ := exact_pending v.length hv
      simp only [polyStep,hp,ht,Option.map_some,Option.some.injEq] at hpoly
      subst a
      exact ⟨k,by simpa [polyNumerator,hp,polyValue_zero v hz] using hv',hs'⟩

theorem orbit_exact_extends {S : Type} {C : List S} {T : SuffixRule S}
    {P0 : Nat} {s0 : S} {allowed : S → Nat → Prop}
    (H : ∀ s ∈ C, ∀ k, allowed s k → ExactSafe C T k s)
    (h0 : s0 ∈ C) (B : RootAdmissible C T P0 s0 allowed)
    {P s r} (h : Orbit T P0 s0 P s r) :
    ∃ t v, T s (polyPhase P) = some (t,v) ∧
      Orbit T P0 s0 ((divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v)
        t (if polyPhase P then r+1 else 0) := by
  obtain ⟨k,hv,hs⟩ := orbit_exact_invariant H h0 B h
  have ht : ∃ t v, T s (polyPhase P) = some (t,v) := by
    cases k with
    | zero =>
      obtain ⟨t,v,ht,_⟩ := hs
      exact ⟨t,v,by simpa [exact_zero_phase hv] using ht⟩
    | succ k =>
      obtain ⟨t,v,ht,_,_⟩ := hs
      exact ⟨t,v,by simpa [(exact_pending 0 hv).1] using ht⟩
  obtain ⟨t,v,ht⟩ := ht
  let a : PolyResult S := ⟨(divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v,t,v.length+polyDelta P⟩
  have ha : polyStep T P s = some a := by simp [polyStep,ht,a]
  exact ⟨t,v,ht,Orbit.advance h ha⟩

#print axioms exact_pending
#print axioms orbit_exact_invariant
#print axioms orbit_exact_extends
end F368.ExactExcursion

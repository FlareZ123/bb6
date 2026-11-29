import BoundedExcursion
import F368PolyDynamics
namespace F368.ValuationBridge
open BoundedExcursion

def Divisible (k P : Nat) : Prop := ∃ H, P = mulXPow k H

theorem divX_shift_even (P m : Nat) (h : polyParity P = false) :
    divX (P <<< m) = divX P <<< m := by
  apply mulX_injective
  calc
    mulX (divX (P <<< m)) = P <<< m := by simp [mulX_divX,polyParity_shift,h]
    _ = (mulX (divX P)) <<< m := by simp [mulX_divX,h]
    _ = mulX (divX P <<< m) := (mulX_shift _ _).symm

theorem shift_cancel (k P m : Nat) (h : Divisible k (P <<< m)) : Divisible k P := by
  induction k generalizing P with
  | zero => exact ⟨P,rfl⟩
  | succ k ih =>
    obtain ⟨H,hH⟩ := h
    have hp : polyParity P = false := by
      rw [← polyParity_shift P m,hH,mulXPow,polyParity_mulX]
    have hQ : divX P <<< m = mulXPow k H := by
      rw [← divX_shift_even P m hp,hH,mulXPow,divX_mulX]
    obtain ⟨G,hG⟩ := ih (divX P) ⟨H,hQ⟩
    exact ⟨G,by rw [mulXPow,← hG,mulX_divX,hp]; simp⟩

theorem phase_divisible (P : Nat) (hp : polyPhase P = true) : Divisible 1 P := by
  have hpar : polyParity P = false := by simpa [polyPhase] using hp
  exact ⟨divX P,by rw [mulXPow,mulXPow,mulX_divX,hpar]; simp⟩

theorem polyValue_zero (v : List Bool) (h : ∀ b ∈ v, b = false) : polyValue 0 v = 0 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    have hb : b = false := h b (by simp)
    subst b
    rw [polyValue_cons]
    exact ih (fun x hx => h x (by simp [hx]))

theorem guard {K P r : Nat} (hr : r ≤ K) (h : ¬ Divisible (K+1-r) P)
    (hp : polyPhase P = true) : r < K := by
  by_cases hlt : r < K
  · exact hlt
  · exfalso
    have he : K+1-r = 1 := by omega
    rw [he] at h
    exact h (phase_divisible P hp)

/-- Every permitted pending step preserves the remaining valuation budget;
    a clean step starts a new budget, supplied by the root-specific premise. -/
theorem invariant_step {S : Type} {C : List S} {T : SuffixRule S} {K : Nat}
    (H : ∀ t ∈ C, RowSafe C T K t) {P r : Nat} {s : S} {a : PolyResult S}
    (hi : Invariant C T K s r) (hn : ¬ Divisible (K+1-r) P)
    (hpoly : polyStep T P s = some a)
    (hclean : polyPhase P = false → ¬ Divisible (K+1) a.code) :
    Invariant C T K a.suffix (if polyPhase P then r+1 else 0) ∧
      ¬ Divisible (K+1-(if polyPhase P then r+1 else 0)) a.code := by
  obtain ⟨t,v,hT,hi',hz⟩ := BoundedExcursion.step H hi (polyPhase P) (guard hi.1 hn)
  simp only [polyStep,hT,Option.map_some,Option.some.injEq] at hpoly
  subst a
  refine ⟨hi',?_⟩
  cases hp : polyPhase P with
  | false => simpa [hp] using hclean hp
  | true =>
    intro hd
    have hzero := polyValue_zero v (hz hp)
    have hshift : Divisible (K-r) (divX P <<< v.length) := by
      simpa [hp,polyNumerator,hzero,show K+1-(r+1)=K-r by omega] using hd
    obtain ⟨G,hG⟩ := shift_cancel _ _ _ hshift
    have hpar : polyParity P = false := by simpa [polyPhase] using hp
    apply hn
    refine ⟨G,?_⟩
    have he : K+1-r = (K-r)+1 := by have := hi.1; omega
    rw [he,mulXPow,← hG,mulX_divX,hpar]
    simp

/-- Successful finite prefixes only: the premise at clean boundaries does not
    assume an infinite orbit or success at the next return. -/
inductive Orbit {S : Type} (T : SuffixRule S) (P0 : Nat) (s0 : S) : Nat → S → Nat → Prop where
  | start : Orbit T P0 s0 P0 s0 0
  | advance {P s r a} : Orbit T P0 s0 P s r → polyStep T P s = some a →
      Orbit T P0 s0 a.code a.suffix (if polyPhase P then r+1 else 0)

theorem orbit_invariant {S : Type} {C : List S} {T : SuffixRule S} {K P0 : Nat} {s0 : S}
    (H : ∀ t ∈ C, RowSafe C T K t) (h0 : s0 ∈ C)
    (B : ∀ P s, Orbit T P0 s0 P s 0 → ¬ Divisible (K+1) P)
    {P s r} (h : Orbit T P0 s0 P s r) :
    Invariant C T K s r ∧ ¬ Divisible (K+1-r) P := by
  induction h with
  | start => exact ⟨init H h0,by simpa using B P0 s0 Orbit.start⟩
  | @advance P s r a hprev hpoly ih =>
    apply invariant_step H ih.1 ih.2 hpoly
    intro hp
    exact B a.code a.suffix (by simpa [hp] using Orbit.advance hprev hpoly)

theorem orbit_extends {S : Type} {C : List S} {T : SuffixRule S} {K P0 : Nat} {s0 : S}
    (H : ∀ t ∈ C, RowSafe C T K t) (h0 : s0 ∈ C)
    (B : ∀ P s, Orbit T P0 s0 P s 0 → ¬ Divisible (K+1) P)
    {P s r} (h : Orbit T P0 s0 P s r) :
    ∃ t v, T s (polyPhase P) = some (t,v) ∧
      Orbit T P0 s0 ((divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v)
        t (if polyPhase P then r+1 else 0) := by
  obtain ⟨hi,hn⟩ := orbit_invariant H h0 B h
  obtain ⟨t,v,ht,_,_⟩ := BoundedExcursion.step H hi (polyPhase P) (guard hi.1 hn)
  let a : PolyResult S := ⟨(divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v,t,v.length+polyDelta P⟩
  have ha : polyStep T P s = some a := by simp [polyStep,ht,a]
  exact ⟨t,v,ht,Orbit.advance h ha⟩

#print axioms shift_cancel
#print axioms invariant_step
#print axioms orbit_extends
end F368.ValuationBridge

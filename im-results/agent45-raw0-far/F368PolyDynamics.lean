import F368PolyJump
namespace F368

/-- A suffix transducer returns the new suffix and a finite block word to
    append. Its result depends only on the pending phase and suffix. -/
abbrev SuffixRule (S : Type) := S → Bool → Option (S × List Bool)

def polyPhase (P : Nat) : Bool := !polyParity P

def polyDelta (P : Nat) : Nat := if polyPhase P then 0 else 1

def polyNumerator (P : Nat) : Nat :=
  if polyPhase P then P else (P <<< 1) ^^^ 1

structure PolyResult (S : Type) where
  code : Nat
  suffix : S
  exponent : Nat
  deriving Repr

def polyStep {S : Type} (T : SuffixRule S) (P : Nat) (s : S) : Option (PolyResult S) :=
  (T s (polyPhase P)).map fun (t,v) =>
    ⟨(divX (polyNumerator P) <<< v.length) ^^^ polyValue 0 v,
      t,v.length+polyDelta P⟩

theorem polyPhase_word (w : List Bool) : polyPhase (polyWord w) = (blockScan false w).phase := by
  rw [polyPhase,polyParity_word,blockScan_phase,Bool.not_not]

theorem divX_blockScan (w : List Bool) :
    divX (polyNumerator (polyWord w)) = polyWord (blockScan false w).out := by
  rw [polyNumerator,polyPhase_word,← blockScan_polynomial,divX_mulX]

/-- Connect the exact binary-word scan to one polynomial/suffix transition. -/
theorem polyStep_word {S : Type} (T : SuffixRule S) (w : List Bool) (s t : S) (v : List Bool)
    (h : T s (blockScan false w).phase = some (t,v)) :
    polyStep T (polyWord w) s =
      some ⟨polyWord ((blockScan false w).out++v),t,v.length+polyDelta (polyWord w)⟩ := by
  simp only [polyStep,polyPhase_word,h,Option.map_some,divX_blockScan,polyWord_append]

theorem polyPhase_perturb (P k H : Nat) :
    polyPhase (P ^^^ mulXPow (k+1) H) = polyPhase P := by
  rw [polyPhase,polyParity_xor,mulXPow,polyParity_mulX,Bool.xor_false]
  rfl

theorem polyDelta_perturb (P k H : Nat) :
    polyDelta (P ^^^ mulXPow (k+1) H) = polyDelta P := by
  rw [polyDelta,polyDelta,polyPhase_perturb]

theorem divX_perturb (P k H : Nat) :
    divX (polyNumerator (P ^^^ mulXPow (k+1) H)) =
      divX (polyNumerator P) ^^^ mulXPow k (H <<< polyDelta P) := by
  unfold polyNumerator polyDelta
  rw [polyPhase_perturb]
  cases h : polyPhase P <;> simp only [ite_true,ite_false,Bool.false_eq_true,Nat.shiftLeft_zero]
  · rw [Nat.shiftLeft_xor_distrib]
    rw [show (P <<< 1) ^^^ (mulXPow (k+1) H <<< 1) ^^^ 1 = ((P <<< 1) ^^^ 1) ^^^ (mulXPow (k+1) H <<< 1) by ac_rfl]
    rw [← mulXPow_shift,divX_xor,mulXPow,divX_mulX]
  · rw [divX_xor,mulXPow,divX_mulX]

/-- For a single transition, an X^(k+1) perturbation cannot affect the
    phase decision or suffix; its image is X^k times the monomial shift. -/
theorem polyStep_perturb {S : Type} (T : SuffixRule S) (P k H : Nat) (s : S) :
    polyStep T (P ^^^ mulXPow (k+1) H) s =
      (polyStep T P s).map (fun r => {r with code := r.code ^^^ mulXPow k (H <<< r.exponent)}) := by
  unfold polyStep
  rw [polyPhase_perturb,polyDelta_perturb,divX_perturb]
  cases h : T s (polyPhase P) with
  | none => rfl
  | some v =>
    rcases v with ⟨t,v⟩
    simp only [Option.map_some,Nat.shiftLeft_xor_distrib,← mulXPow_shift,← Nat.shiftLeft_add]
    congr 2
    rw [Nat.add_comm (polyDelta P) v.length]
    ac_rfl

def polyAdvance {S : Type} (T : SuffixRule S) : Nat → Nat → S → Option (PolyResult S)
  | 0,P,s => some ⟨P,s,0⟩
  | n+1,P,s => (polyStep T P s).bind fun a =>
    (polyAdvance T n a.code a.suffix).map fun b => {b with exponent := a.exponent+b.exponent}

/-- The exact n-step future depends only on the initial residue modulo
    X^n.  Any omitted multiple X^(n+k)H is propagated by a single monomial. -/
theorem polyAdvance_perturb {S : Type} (T : SuffixRule S) (n k P H : Nat) (s : S) :
    polyAdvance T n (P ^^^ mulXPow (n+k) H) s =
      (polyAdvance T n P s).map (fun r => {r with code := r.code ^^^ mulXPow k (H <<< r.exponent)}) := by
  induction n generalizing P H s with
  | zero => simp [polyAdvance]
  | succ n ih =>
    rw [Nat.succ_add,polyAdvance,polyStep_perturb,polyAdvance]
    cases h : polyStep T P s with
    | none => rfl
    | some a =>
      simp only [Option.map_some,Option.bind_some]
      rw [ih]
      cases h' : polyAdvance T n a.code a.suffix with
      | none => rfl
      | some b =>
        simp only [Option.map_some,← Nat.shiftLeft_add]

theorem polyAdvance_dyadic {S : Type} (T : SuffixRule S) (j P H : Nat) (s : S) :
    polyAdvance T (2^j) (P ^^^ H ^^^ (H <<< (2^j))) s =
      (polyAdvance T (2^j) P s).map (fun r => {r with code := r.code ^^^ (H <<< r.exponent)}) := by
  have h := polyAdvance_perturb T (2^j) 0 P H s
  simp only [Nat.add_zero,mulXPow,mulXPow_dyadic] at h
  rw [Nat.xor_assoc]
  exact h

#print axioms polyStep_word
#print axioms polyAdvance_perturb
#print axioms polyAdvance_dyadic
end F368

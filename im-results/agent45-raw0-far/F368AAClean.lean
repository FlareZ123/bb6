import F368ValuationHazard
namespace F368
namespace AAClean

open NestedFatal (word V)
open ValuationHazard (AA Ablank)

-- Multiplication by d=1+z+z^2, followed by the affine offset 1.
def aaD (P : Nat) : Nat := mulX P ^^^ (P <<< 2)
def aaW (P : Nat) : Nat := aaD P ^^^ 1

def clean (P : Nat) : Nat :=
  (divX ((P <<< 1) ^^^ 1) <<< 1) ^^^ 1

theorem aaD_xor (a b : Nat) : aaD (a ^^^ b) = aaD a ^^^ aaD b := by
  simp only [aaD,mulX_xor,Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem aaD_shift (P k : Nat) : aaD (P <<< k) = aaD P <<< k := by
  simp only [aaD,mulX_shift,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
  rw [Nat.add_comm k 2]

theorem aaD_mulX (P : Nat) : aaD (mulX P) = mulX (aaD P) := by
  simp only [aaD,mulX_xor,mulX_shift]

theorem aaW_parity (P : Nat) : polyParity (aaW P) = !polyParity P := by
  rw [aaW,aaD,polyParity_xor,polyParity_xor,polyParity_mulX,polyParity_shift]
  have h : polyParity 1 = true := polyParity_bit true
  rw [h]
  cases polyParity P <;> rfl

theorem clean_mulX (P : Nat) (h : polyParity P = true) :
    mulX (clean P) = (P <<< 2) ^^^ 1 := by
  have hp : polyParity ((P <<< 1) ^^^ 1) = false := by
    rw [polyParity_xor,polyParity_shift,h,show polyParity 1 = true from polyParity_bit true]
    rfl
  rw [clean,mulX_xor,mulX_shift,mulX_divX,hp]
  simp only [Bool.toNat_false,Nat.xor_zero,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
  change (P <<< 2) ^^^ 2 ^^^ 3 = _
  exact xor_three _

/-- The AA clean return loses exactly one X factor of the affine residual. -/
theorem clean_residual (P : Nat) (h : polyParity P = true) :
    mulX (aaW (clean P)) = aaW P <<< 2 := by
  calc
    mulX (aaW (clean P)) = aaD (mulX (clean P)) ^^^ mulX 1 := by
      rw [aaW,mulX_xor,aaD_mulX]
    _ = (aaD P <<< 2) ^^^ aaD 1 ^^^ mulX 1 := by
      rw [clean_mulX P h,aaD_xor,aaD_shift]
    _ = (aaD P <<< 2) ^^^ (1 <<< 2) := by
      rw [Nat.xor_assoc]
      rfl
    _ = aaW P <<< 2 := by
      rw [aaW,Nat.shiftLeft_xor_distrib]

inductive CleanPath : Nat → Nat → Nat → Prop where
  | zero (P : Nat) : CleanPath 0 P P
  | next {n P Q : Nat} : polyParity P = true →
      CleanPath n (clean P) Q → CleanPath (n+1) P Q

/-- A known X^n factor of the residual gives n genuine clean polynomial
    transitions, with the quotient shifted by z^(2n). -/
theorem cleanPath_of_div (n P H : Nat) (h : aaW P = mulXPow n H) :
    ∃ Q, CleanPath n P Q ∧ aaW Q = H <<< (2*n) := by
  induction n generalizing P H with
  | zero => exact ⟨P,.zero P,by simpa [mulXPow] using h⟩
  | succ n ih =>
    have hpw : polyParity (aaW P) = false := by
      rw [h,mulXPow,polyParity_mulX]
    have hp : polyParity P = true := by
      rw [aaW_parity] at hpw
      cases he : polyParity P <;> simp_all
    have he : mulX (aaW (clean P)) = mulX (mulXPow n (H <<< 2)) := by
      calc
        mulX (aaW (clean P)) = aaW P <<< 2 := clean_residual P hp
        _ = mulXPow (n+1) H <<< 2 := by rw [h]
        _ = mulXPow (n+1) (H <<< 2) := (mulXPow_shift (n+1) H 2).symm
        _ = mulX (mulXPow n (H <<< 2)) := rfl
    obtain ⟨Q,hpath,hq⟩ := ih (clean P) (H <<< 2) (mulX_injective he)
    refine ⟨Q,.next hp hpath,?_⟩
    rw [hq,← Nat.shiftLeft_add]
    congr 1
    omega

/-- If the quotient is odd, the clean path ends at the first pending
    phase: there are exactly n clean AA transitions. -/
theorem exact_clean_streak (n P H : Nat)
    (h : aaW P = mulXPow n H) (hodd : polyParity H = true) :
    ∃ Q, CleanPath n P Q ∧ polyParity Q = false ∧ aaW Q = H <<< (2*n) := by
  obtain ⟨Q,hpath,hq⟩ := cleanPath_of_div n P H h
  have hp := congrArg polyParity hq
  rw [aaW_parity,polyParity_shift,hodd] at hp
  have hQ : polyParity Q = false := by
    cases he : polyParity Q <;> simp_all
  exact ⟨Q,hpath,hQ,hq⟩

def cleanWord (w : List Bool) : List Bool :=
  (blockScan false w).out ++ [true]

theorem word_append_V (w : List Bool) (l : Tape) :
    word (w++[true]) l = word w (pre V l) := by
  unfold word
  rw [bitWords_append,pairs_append]
  rfl

/-- The exact physical AA suffix rule; the right tail is arbitrary. -/
theorem cleanAA_suffix (r : Tape) :
    run 23 (d AA r) = some (a (pre V AA) r) := rfl

theorem cleanWord_poly (w : List Bool) (h : polyParity (polyWord w) = true) :
    polyWord (cleanWord w) = clean (polyWord w) := by
  have hp : (blockScan false w).phase = false := by
    rw [← polyPhase_word,polyPhase,h]
    rfl
  have hd := divX_blockScan w
  simp only [polyNumerator,polyPhase_word,hp,Bool.false_eq_true,ite_false] at hd
  rw [cleanWord,polyWord_append,← hd]
  rfl

/-- One AA clean return in the original machine, not merely a polynomial
    update, with all prefix lengths quantified. -/
theorem cleanWord_round (w : List Bool) (h : polyParity (polyWord w) = true) :
    ∃ n, run n (a (word w AA) blank) =
      some (a (word (cleanWord w) AA) blank) := by
  have hp : (blockScan false w).phase = false := by
    rw [← polyPhase_word,polyPhase,h]
    rfl
  have hs : ∀ r : Tape, run 23 (d (blockLeft (blockScan false w).phase AA) r) =
      some (a (pre V AA) r) := by
    intro r
    rw [hp]
    exact cleanAA_suffix r
  have ht := blockSuffixReturn w AA (pre V AA) blank 23 hs
  refine ⟨4+((blockScan false w).ticks+23+2*(bitWords (blockScan false w).out).length),?_⟩
  rw [cleanWord,word_append_V]
  exact run_comp (Ablank (word w AA)) ht

/-- Transfer the entire exact polynomial clean streak back to the source
    machine. The final configuration really has a pending prefix. -/
theorem cleanPath_source {n P Q : Nat} (h : CleanPath n P Q)
    (w : List Bool) (hw : polyWord w = P) :
    ∃ w' t, run t (a (word w AA) blank) =
      some (a (word w' AA) blank) ∧ polyWord w' = Q := by
  induction h generalizing w with
  | zero P => exact ⟨w,0,rfl,hw⟩
  | @next n P Q hp hpath ih =>
    have hpw : polyParity (polyWord w) = true := by rw [hw]; exact hp
    obtain ⟨t,ht⟩ := cleanWord_round w hpw
    have hc : polyWord (cleanWord w) = clean P := by rw [cleanWord_poly w hpw,hw]
    obtain ⟨w',u,hu,hq⟩ := ih (cleanWord w) hc
    exact ⟨w',t+u,run_comp ht hu,hq⟩

theorem exact_clean_source (w : List Bool) (n H : Nat)
    (h : aaW (polyWord w) = mulXPow n H) (hodd : polyParity H = true) :
    ∃ w' t, run t (a (word w AA) blank) =
      some (a (word w' AA) blank) ∧
      (blockScan false w').phase = true ∧
      aaW (polyWord w') = H <<< (2*n) := by
  obtain ⟨Q,hp,hq,hr⟩ := exact_clean_streak n (polyWord w) H h hodd
  obtain ⟨w',t,ht,hw⟩ := cleanPath_source hp w rfl
  refine ⟨w',t,ht,?_,?_⟩
  · rw [← polyPhase_word,polyPhase,hw,hq]
    rfl
  · rw [hw,hr]

#print axioms clean_residual
#print axioms exact_clean_streak
#print axioms cleanWord_round
#print axioms cleanPath_source
#print axioms exact_clean_source
end AAClean
end F368

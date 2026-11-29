import BB429PrefixSeparationSource

namespace BB429.PrefixSeparation

/-- A high-prefix cover whose first coefficient is an interval [L/T,U/T]. -/
def rangeSeparated (T L U g h : Int) : Nat → Int → Int → Int → Bool
  | 0, t,p,q => decide (9*g*t*t≤h*lo T U t p q ∨ 9*g*t*t≤h*negHi T L t p q)
  | n+1,t,p,q =>
      if 9*g*t*t≤h*lo T U t p q ∨ 9*g*t*t≤h*negHi T L t p q then true
      else rangeSeparated T L U g h n (4*t) (4*p) (4*q) &&
           rangeSeparated T L U g h n (4*t) (4*p+1) (4*q) &&
           rangeSeparated T L U g h n (4*t) (4*p) (4*q+1) &&
           rangeSeparated T L U g h n (4*t) (4*p+1) (4*q+1)

private theorem range_gap (A c T L U g h t p q : Int)
    (hA : 0<A) (hh : 0≤h) (ht : 0≤t) (hq : 0≤q)
    (hL : A*L≤c*T) (hU : c*T≤A*U)
    (hg : 9*g*t*t≤h*lo T U t p q ∨ 9*g*t*t≤h*negHi T L t p q) :
    9*(A*g)*t*t≤(T*h)*lo A c t p q ∨ 9*(A*g)*t*t≤(T*h)*negHi A c t p q := by
  rcases hg with hg|hg
  · left
    have h1 := Int.mul_le_mul_of_nonneg_left hU (show 0≤3*t*(3*q+1) by repeat (first | omega | apply Int.mul_nonneg))
    have h2 : A*lo T U t p q≤T*lo A c t p q := by unfold lo; grind +ring
    have h3 := Int.mul_le_mul_of_nonneg_left hg (show 0≤A by omega)
    have h4 := Int.mul_le_mul_of_nonneg_left h2 hh
    grind +ring
  · right
    have h1 := Int.mul_le_mul_of_nonneg_left hL (show 0≤9*t*q by repeat (first | omega | apply Int.mul_nonneg))
    have h2 : A*negHi T L t p q≤T*negHi A c t p q := by unfold negHi; grind +ring
    have h3 := Int.mul_le_mul_of_nonneg_left hg (show 0≤A by omega)
    have h4 := Int.mul_le_mul_of_nonneg_left h2 hh
    grind +ring

/-- One finite range cover yields the fixed-coefficient checker for every
    positive scale A and c in the certified normalized interval. -/
theorem range_to_separated (A c T L U g h : Int) (n : Nat) (t p q : Int)
    (hA : 0<A) (hh : 0≤h) (ht : 0≤t) (hq : 0≤q)
    (hL : A*L≤c*T) (hU : c*T≤A*U)
    (hc : rangeSeparated T L U g h n t p q=true) :
    separated A c (A*g) (T*h) n t p q=true := by
  induction n generalizing t p q with
  | zero =>
    simp only [rangeSeparated,decide_eq_true_eq] at hc
    simp only [separated,decide_eq_true_eq]
    exact range_gap A c T L U g h t p q hA hh ht hq hL hU hc
  | succ n ih =>
    simp only [rangeSeparated] at hc
    simp only [separated]
    split
    · rfl
    next hn =>
      split at hc
      next hg => exact False.elim (hn (range_gap A c T L U g h t p q hA hh ht hq hL hU hg))
      next hg =>
        simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨⟨ih (4*t) (4*p) (4*q) (by omega) (by omega) hc.1.1.1,
          ih (4*t) (4*p+1) (4*q) (by omega) (by omega) hc.1.1.2⟩,
          ih (4*t) (4*p) (4*q+1) (by omega) (by omega) hc.1.2⟩,
          ih (4*t) (4*p+1) (4*q+1) (by omega) (by omega) hc.2⟩

/-- Exact interval of the normalized c=1+12C coefficient for an arbitrary
    continuation of a high prefix p, with the leading-one exponent k.
    The finite-tail deficit absorbs the additive one in c. -/
theorem first_prefix_interval (p : Int) (f : Nat) (tail : List Bool)
    (c : Int) (hc : c=1+12*normalizedWord p tail) :
    (4:Int)^(f+tail.length)*(12*p)≤c*4^f ∧
    c*4^f≤(4:Int)^(f+tail.length)*(12*p+4) := by
  obtain ⟨hlo,hhi⟩ := highValue_bounds tail
  have hT : 0<(4:Int)^f := Int.pow_pos (by decide)
  have hp : 0<(4:Int)^tail.length := Int.pow_pos (by decide)
  have h1 : 12*p*4^tail.length≤c := by unfold normalizedWord at hc; grind +ring
  have h2 : c≤(12*p+4)*4^tail.length := by unfold normalizedWord at hc; grind +ring
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (show 0≤(4:Int)^f by omega)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (show 0≤(4:Int)^f by omega)
  rw [Int.pow_add]
  constructor <;> grind +ring

#print axioms range_to_separated
#print axioms first_prefix_interval
end BB429.PrefixSeparation

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

/-- Range certificates cover infinitely many distinct first words. The
    high-word error budget now cancels A=4^k from both sides. -/
theorem numList_no_third_range (c N Q T L U g h : Int) (k cut n : Nat) (bs ds : List Bool)
    (hT : 0<T) (hh : 0<h)
    (hc : 12*(4:Int)^k≤c) (hc' : c≤17*(4:Int)^k)
    (hL : (4:Int)^k*L≤c*T) (hU : c*T≤(4:Int)^k*U)
    (hN : 0≤N) (hQ : 0≤Q)
    (hB : (4:Int)^cut≤value bs) (hn : n≤cut) (hj : n+k+2≤2*cut)
    (hcert : rangeSeparated T L U g h n 1 1 1=true)
    (hrel : 100*gapError c N Q cut≤243*4^cut)
    (hgap : 8*gapError c N Q cut*(T*h)<81*4^cut*g) :
    numList c N Q (count 0 bs) bs ≠ 216*c*value ds := by
  let A : Int := 4^k
  have hA : 0<A := Int.pow_pos (by decide)
  have hcert' := range_to_separated A c T L U g h n 1 1 1 hA (by omega) (by decide) (by decide) hL hU hcert
  have hgap' := Int.mul_lt_mul_of_pos_right hgap hA
  apply numList_no_third_from_cutoff c N Q (A*g) (T*h) k cut n bs ds hc hc' hN hQ (Int.mul_pos hT hh) hB hn hj hcert' hrel
  change 8*A*gapError c N Q cut*(T*h)<81*4^cut*(A*g)
  grind +ring

#print axioms numList_no_third_range
end BB429.DoubleResonance

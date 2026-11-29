import Lean

namespace BB429.PrefixSeparation

/-- The cleared-denominator rectangle test for a positive gap.
    p,q are leading Cantor prefixes with denominator t; H and J
    are the leading powers of B and D. E bounds the numerator error
    per unit B. No floating-point approximation is involved. -/
theorem positive_rectangle (A c H J t p q B D E : Int)
    (hA : 0 < A) (hc : 0 < c) (hH : 0 < H) (hJ : 0 < J)
    (ht : 0 < t) (hp : 0 ≤ p) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hscale : H*H = 16*A*J)
    (hx : p*H ≤ t*B) (hy : 3*t*D ≤ (3*q+1)*J)
    (hb : 3*B ≤ 4*H)
    (herr : 243*B*B - 216*c*D ≤ E*B)
    (hgap : 8*A*t*t*E < 9*(162*A*p*p-3*c*t*(3*q+1))*H) : False := by
  have hph : 0 ≤ p*H := Int.mul_nonneg hp (by omega)
  have htb : 0 ≤ t*B := Int.mul_nonneg (by omega) hB
  have hsq := Int.mul_le_mul hx hx hph htb
  have hs := Int.mul_le_mul_of_nonneg_left hsq (show 34992*A ≥ 0 by omega)
  have hd := Int.mul_le_mul_of_nonneg_left hy (show 10368*A*c*t ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have he := Int.mul_le_mul_of_nonneg_left herr (show 144*A*t*t ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have hb' := Int.mul_le_mul_of_nonneg_left hb (show 48*A*t*t*E ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have hg := Int.mul_lt_mul_of_pos_right hgap hH
  have h1 : 216*(162*A*p*p-3*c*t*(3*q+1))*H*H ≤ 144*A*t*t*(243*B*B-216*c*D) := by
    calc
      _ = 34992*A*(p*H*(p*H)) - 648*c*t*(3*q+1)*(H*H) := by grind +ring
      _ = 34992*A*(p*H*(p*H)) - 10368*A*c*t*((3*q+1)*J) := by rw [hscale]; grind +ring
      _ ≤ 34992*A*(t*B*(t*B)) - 10368*A*c*t*(3*t*D) := Int.sub_le_sub hs hd
      _ = _ := by grind +ring
  have h2 : 144*A*t*t*(E*B) ≤ 192*A*t*t*E*H := by
    calc
      _ = 48*A*t*t*E*(3*B) := by grind +ring
      _ ≤ 48*A*t*t*E*(4*H) := hb'
      _ = _ := by grind +ring
  have h3 := Int.le_trans h1 (Int.le_trans he h2)
  have hg' : 192*A*t*t*E*H < 216*(162*A*p*p-3*c*t*(3*q+1))*H*H := by
    grind +ring
  exact (Int.not_lt_of_ge h3) hg'

/-- The analogous rectangle test for a negative gap. -/
theorem negative_rectangle (A c H J t p q B D E : Int)
    (hA : 0 < A) (hc : 0 < c) (hH : 0 < H) (hJ : 0 < J)
    (ht : 0 < t) (hp : 0 ≤ p) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hscale : H*H = 16*A*J)
    (hx : 3*t*B ≤ (3*p+1)*H) (hy : q*J ≤ t*D)
    (hb : 3*B ≤ 4*H)
    (herr : 216*c*D - 243*B*B ≤ E*B)
    (hgap : 8*A*t*t*E < 9*(9*c*t*q-18*A*(3*p+1)^2)*H) : False := by
  have hph : 0 ≤ (3*p+1)*H := Int.mul_nonneg (by omega) (by omega)
  have htb : 0 ≤ 3*t*B := Int.mul_nonneg (by omega) hB
  have hsq := Int.mul_le_mul hx hx htb hph
  have hs := Int.mul_le_mul_of_nonneg_left hsq (show 3888*A ≥ 0 by omega)
  have hd := Int.mul_le_mul_of_nonneg_left hy (show 31104*A*c*t ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have he := Int.mul_le_mul_of_nonneg_left herr (show 144*A*t*t ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have hb' := Int.mul_le_mul_of_nonneg_left hb (show 48*A*t*t*E ≥ 0 by repeat (first | omega | apply Int.mul_nonneg))
  have hg := Int.mul_lt_mul_of_pos_right hgap hH
  have h1 : 216*(9*c*t*q-18*A*(3*p+1)^2)*H*H ≤ 144*A*t*t*(216*c*D-243*B*B) := by
    calc
      _ = 1944*c*t*q*(H*H) - 3888*A*((3*p+1)*H*((3*p+1)*H)) := by grind +ring
      _ = 31104*A*c*t*(q*J) - 3888*A*((3*p+1)*H*((3*p+1)*H)) := by rw [hscale]; grind +ring
      _ ≤ 31104*A*c*t*(t*D) - 3888*A*(3*t*B*(3*t*B)) := Int.sub_le_sub hd hs
      _ = _ := by grind +ring
  have h2 : 144*A*t*t*(E*B) ≤ 192*A*t*t*E*H := by
    calc
      _ = 48*A*t*t*E*(3*B) := by grind +ring
      _ ≤ 48*A*t*t*E*(4*H) := hb'
      _ = _ := by grind +ring
  have h3 := Int.le_trans h1 (Int.le_trans he h2)
  have hg' : 192*A*t*t*E*H < 216*(9*c*t*q-18*A*(3*p+1)^2)*H*H := by
    grind +ring
  exact (Int.not_lt_of_ge h3) hg'

#print axioms positive_rectangle
#print axioms negative_rectangle
end BB429.PrefixSeparation

namespace BB429.PrefixSeparation

def digit (b : Bool) : Int := if b then 1 else 0

def highValue : List Bool → Int
  | [] => 0
  | b::bs => digit b * 4^bs.length + highValue bs

def normalizedWord (p : Int) (bs : List Bool) : Int := p*4^bs.length + highValue bs

theorem highValue_bounds (bs : List Bool) : 0≤highValue bs ∧ 3*highValue bs<(4:Int)^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hp : 0<(4:Int)^bs.length := Int.pow_pos (by decide)
    cases b <;> simp [highValue,digit,Int.pow_succ] <;> omega

theorem normalizedWord_cons (p : Int) (b : Bool) (bs : List Bool) :
    normalizedWord p (b::bs) = normalizedWord (4*p+digit b) bs := by
  simp [normalizedWord,highValue,Int.pow_succ]
  grind +ring

theorem prefix_bounds (t p : Int) (bs : List Bool) (ht : 0≤t) :
    p*(t*4^bs.length) ≤ t*normalizedWord p bs ∧
    3*t*normalizedWord p bs ≤ (3*p+1)*(t*4^bs.length) := by
  obtain ⟨hl,hu⟩ := highValue_bounds bs
  have hl' := Int.mul_le_mul_of_nonneg_left hl ht
  have hu' := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hu) ht
  dsimp [normalizedWord]
  constructor <;> grind +ring

/-- Both interval-gap signs, in cleared-denominator form. -/
def lo (A c t p q : Int) : Int := 162*A*p*p-3*c*t*(3*q+1)
def negHi (A c t p q : Int) : Int := 9*c*t*q-18*A*(3*p+1)^2

/-- The checker accepts a finite four-way interval cover with common
    positive rational gap g/h; it never accepts an unresolved leaf. -/
def separated (A c g h : Int) : Nat → Int → Int → Int → Bool
  | 0, t, p, q => decide (9*g*t*t ≤ h*lo A c t p q ∨ 9*g*t*t ≤ h*negHi A c t p q)
  | n+1, t, p, q =>
      if 9*g*t*t ≤ h*lo A c t p q ∨ 9*g*t*t ≤ h*negHi A c t p q then true
      else separated A c g h n (4*t) (4*p) (4*q) &&
        separated A c g h n (4*t) (4*p+1) (4*q) &&
        separated A c g h n (4*t) (4*p) (4*q+1) &&
        separated A c g h n (4*t) (4*p+1) (4*q+1)

private theorem local_budget (A H t E g h v : Int)
    (hH : 0<H) (ht : 0<t) (hh : 0<h)
    (hb : 8*A*E*h < 81*H*g) (hv : 9*g*t*t≤h*v) :
    8*A*t*t*E<9*v*H := by
  have ht2 : 0<t*t := Int.mul_pos ht ht
  have hb' := Int.mul_lt_mul_of_pos_right hb ht2
  have hv' := Int.mul_le_mul_of_nonneg_right hv (show 0≤9*H by omega)
  have hp : h*(8*A*t*t*E)<h*(9*v*H) := by grind +ring
  exact (Int.mul_lt_mul_left hh).mp hp

/-- Every accepted cover excludes the exact numerator equation whenever
    the common perturbation budget is strictly smaller than the gap.
    The finite high-digit words have at least `n` tail digits. -/
theorem separated_sound (A c g h : Int) (n : Nat) (t p q : Int)
    (xs ys : List Bool) (H J B D E : Int)
    (hA : 0<A) (hc : 0<c) (hh : 0<h) (ht : 0<t) (hp : 0≤p)
    (hH : 0<H) (hJ : 0<J) (hB : 0≤B) (hE : 0≤E)
    (hxlen : n≤xs.length) (hylen : n≤ys.length)
    (hX : H=t*4^xs.length) (hY : J=t*4^ys.length)
    (hx : B=normalizedWord p xs) (hy : D=normalizedWord q ys)
    (hscale : H*H=16*A*J) (hb : 3*B≤4*H)
    (he1 : 243*B*B-216*c*D≤E*B) (he2 : 216*c*D-243*B*B≤E*B)
    (hbudget : 8*A*E*h<81*H*g)
    (hcheck : separated A c g h n t p q=true) : False := by
  induction n generalizing t p q xs ys with
  | zero =>
    simp only [separated, decide_eq_true_eq] at hcheck
    have hx' := prefix_bounds t p xs (by omega)
    have hy' := prefix_bounds t q ys (by omega)
    rw [←hx,←hX] at hx'
    rw [←hy,←hY] at hy'
    rcases hcheck with hl|hr
    · exact positive_rectangle A c H J t p q B D E hA hc hH hJ ht hp hB hE hscale hx'.1 hy'.2 hb he1
        (local_budget A H t E g h (lo A c t p q) hH ht hh hbudget hl)
    · exact negative_rectangle A c H J t p q B D E hA hc hH hJ ht hp hB hE hscale hx'.2 hy'.1 hb he2
        (local_budget A H t E g h (negHi A c t p q) hH ht hh hbudget hr)
  | succ n ih =>
    simp only [separated] at hcheck
    split at hcheck
    next hg =>
      have hx' := prefix_bounds t p xs (by omega)
      have hy' := prefix_bounds t q ys (by omega)
      rw [←hx,←hX] at hx'
      rw [←hy,←hY] at hy'
      rcases hg with hl|hr
      · exact positive_rectangle A c H J t p q B D E hA hc hH hJ ht hp hB hE hscale hx'.1 hy'.2 hb he1
          (local_budget A H t E g h (lo A c t p q) hH ht hh hbudget hl)
      · exact negative_rectangle A c H J t p q B D E hA hc hH hJ ht hp hB hE hscale hx'.2 hy'.1 hb he2
          (local_budget A H t E g h (negHi A c t p q) hH ht hh hbudget hr)
    next hg =>
      cases xs with
      | nil => simp at hxlen
      | cons x xs =>
        cases ys with
        | nil => simp at hylen
        | cons y ys =>
          simp only [List.length_cons,Int.pow_succ] at hX hY hxlen hylen
          rw [normalizedWord_cons] at hx hy
          have hX' : H=4*t*4^xs.length := by grind +ring
          have hY' : J=4*t*4^ys.length := by grind +ring
          have hxn : n≤xs.length := by omega
          have hyn : n≤ys.length := by omega
          simp only [Bool.and_eq_true] at hcheck
          cases x <;> cases y <;> simp [digit] at hx hy <;>
            first
            | exact ih (4*t) (4*p) (4*q) xs ys (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.1.1
            | exact ih (4*t) (4*p+1) (4*q) xs ys (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.1.2
            | exact ih (4*t) (4*p) (4*q+1) xs ys (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.1.2
            | exact ih (4*t) (4*p+1) (4*q+1) xs ys (by omega) (by omega) hxn hyn hX' hY' hx hy hcheck.2

#print axioms separated_sound
end BB429.PrefixSeparation

namespace BB429.PrefixSeparation

/-- The low-order-first convention of the original resonance module. -/
def lowValue : List Bool → Int
  | [] => 0
  | b::bs => digit b + 4*lowValue bs

theorem highValue_snoc (xs : List Bool) (b : Bool) :
    highValue (xs++[b]) = 4*highValue xs+digit b := by
  induction xs with
  | nil => simp [highValue]
  | cons x xs ih =>
    simp [highValue, List.length_append, Int.pow_succ, ih]
    grind +ring

theorem normalizedWord_snoc (p : Int) (xs : List Bool) (b : Bool) :
    normalizedWord p (xs++[b]) = 4*normalizedWord p xs+digit b := by
  simp [normalizedWord, List.length_append, Int.pow_succ, highValue_snoc]
  grind +ring

theorem lowValue_nonneg (bs : List Bool) : 0≤lowValue bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [lowValue,digit] <;> omega

/-- Positive low-order-first words admit a leading-one representation,
    including when the original word has arbitrary leading zero padding. -/
theorem positive_repr (bs : List Bool) (h : 0<lowValue bs) :
    ∃ xs : List Bool, lowValue bs=normalizedWord 1 xs := by
  induction bs with
  | nil => simp [lowValue] at h
  | cons b bs ih =>
    by_cases hp : 0<lowValue bs
    · obtain ⟨xs,hx⟩ := ih hp
      refine ⟨xs++[b],?_⟩
      rw [normalizedWord_snoc,lowValue,hx]
      omega
    · have hv := lowValue_nonneg bs
      have hz : lowValue bs=0 := by omega
      cases b <;> simp [lowValue,digit,hz] at h
      exact ⟨[], by simp [lowValue,digit,hz,normalizedWord,highValue]⟩

theorem leading_bounds (xs : List Bool) :
    (4:Int)^xs.length≤normalizedWord 1 xs ∧ 3*normalizedWord 1 xs≤4*(4:Int)^xs.length := by
  simpa using prefix_bounds 1 1 xs (by decide)

theorem leading_power_unique (x : Int) (i j : Nat)
    (hi : (4:Int)^i≤x) (hi' : x<4*(4:Int)^i)
    (hj : (4:Int)^j≤x) (hj' : x<4*(4:Int)^j) : i=j := by
  have mono (a b : Nat) (hab : a≤b) : (4:Int)^a≤4^b := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) hab
    exact_mod_cast h
  by_cases h : i<j
  · have hm := mono (i+1) j (by omega)
    rw [Int.pow_succ] at hm
    omega
  · by_cases h' : j<i
    · have hm := mono (j+1) i (by omega)
      rw [Int.pow_succ] at hm
      omega
    · omega

/-- Relative-error control fixes the candidate third leading power.
    This works for every first word, including both leading-10 and -11. -/
theorem third_leading_bounds (A c H J B D : Int)
    (hA : 0<A) (hH : 0<H) (hJ : 0<J) (hc : 12*A≤c) (hc' : c≤17*A)
    (hb : H≤B) (hb' : 3*B≤4*H) (hscale : H*H=16*A*J)
    (hlo : 99*243*(B*B)≤100*216*c*D)
    (hhi : 100*216*c*D≤101*243*(B*B)) : J<D ∧ D<4*J := by
  have hb2 := Int.mul_le_mul hb hb (by omega) (by omega)
  have hb2' := Int.mul_le_mul hb' hb' (by omega : 0≤3*B) (by omega : 0≤4*H)
  have hcJ := Int.mul_le_mul_of_nonneg_right hc (by omega : 0≤J)
  have hcJ' := Int.mul_le_mul_of_nonneg_right hc' (by omega : 0≤J)
  have hAJ := Int.mul_pos hA hJ
  have hlow : c*J<c*D := by grind +ring
  have hhigh : c*D<4*(c*J) := by grind +ring
  have hcp : 0<c := by omega
  constructor
  · exact (Int.mul_lt_mul_left hcp).mp hlow
  · apply (Int.mul_lt_mul_left hcp).mp
    grind +ring

/-- A complete high-prefix exclusion for arbitrary low-order-first Cantor
    words. Here A=4^k and the caller supplies the length-compatible powers.
    Relative error and the certified positive gap are the only quantitative
    assumptions on the exact numerator F. -/
theorem all_words_no_third (A c F E g h : Int) (n j : Nat) (bs ds : List Bool)
    (hA : 0<A) (hc : 12*A≤c) (hc' : c≤17*A) (hh : 0<h) (hE : 0≤E)
    (hB : 0<lowValue bs)
    (hcert : separated A c g h n 1 1 1=true)
    (hlen : ∀ xs, lowValue bs=normalizedWord 1 xs → n≤xs.length ∧
      (4:Int)^xs.length*(4:Int)^xs.length=16*A*4^j ∧ 8*A*E*h<81*4^xs.length*g)
    (hj : n≤j)
    (hlo : 99*243*(lowValue bs*lowValue bs)≤100*F)
    (hhi : 100*F≤101*243*(lowValue bs*lowValue bs))
    (he1 : 243*lowValue bs*lowValue bs-F≤E*lowValue bs)
    (he2 : F-243*lowValue bs*lowValue bs≤E*lowValue bs) : F≠216*c*lowValue ds := by
  intro hf
  obtain ⟨xs,hx⟩ := positive_repr bs hB
  obtain ⟨hn,hscale,hbudget⟩ := hlen xs hx
  have hxB := leading_bounds xs
  rw [←hx] at hxB
  have hH : 0<(4:Int)^xs.length := Int.pow_pos (by decide)
  have hJ : 0<(4:Int)^j := Int.pow_pos (by decide)
  rw [hf] at hlo hhi he1 he2
  obtain ⟨hD,hD'⟩ := third_leading_bounds A c (4^xs.length) (4^j) (lowValue bs) (lowValue ds)
    hA hH hJ hc hc' hxB.1 hxB.2 hscale (by grind +ring) (by grind +ring)
  obtain ⟨ys,hy⟩ := positive_repr ds (by omega)
  have hyD := leading_bounds ys
  rw [←hy] at hyD
  have hY : 0<(4:Int)^ys.length := Int.pow_pos (by decide)
  have heq := leading_power_unique (lowValue ds) ys.length j hyD.1 (by omega) (by omega) hD'
  have hylen : n≤ys.length := by omega
  have hJ' : (4:Int)^j=1*4^ys.length := by rw [heq]; simp
  exact separated_sound A c g h n 1 1 1 xs ys (4^xs.length) (4^j) (lowValue bs) (lowValue ds) E
    hA (by omega) hh (by decide) (by decide) hH hJ (by omega) hE hn hylen
    (by simp) hJ' hx hy hscale hxB.2 he1 he2 hbudget hcert

#print axioms positive_repr
#print axioms third_leading_bounds
#print axioms all_words_no_third
end BB429.PrefixSeparation

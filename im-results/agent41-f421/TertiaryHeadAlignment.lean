import TertiaryHead
namespace F421TertiaryHead

def alignedFrom (i : Nat) : List Nat → Prop
  | [] => True
  | u::us => 2^(i-1) ∣ u ∧ alignedFrom (i+1) us

theorem boostLength (xs : List Nat) (s : Nat) : (boost s xs).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [boost,ih]

theorem alignedAppend (i : Nat) (xs ys : List Nat)
    (hx : alignedFrom i xs) (hy : alignedFrom (i+xs.length) ys) :
    alignedFrom i (xs++ys) := by
  induction xs generalizing i with
  | nil => simpa using hy
  | cons x xs ih =>
    rcases hx with ⟨h1,h2⟩
    have hy' : alignedFrom (i+1+xs.length) ys := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy
    exact ⟨h1, ih (i+1) h2 hy'⟩

theorem alignedBoost (i s : Nat) (xs : List Nat) (hs : 2^(i-1) ∣ s) (h : alignedFrom i xs) :
    alignedFrom i (boost s xs) := by
  induction xs generalizing i s with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hx,ht⟩
    have hs' : 2^i ∣ 2*s := by
      by_cases hi : i=0
      · simp [hi]
      · have hpow : 2^i=2^(i-1)*2 := by
          calc
            2^i = 2^(i-1+1) := by congr 1; omega
            _ = 2^(i-1)*2 := by rw [Nat.pow_succ]
        rcases hs with ⟨k,hk⟩
        refine ⟨k,?_⟩
        rw [hpow]
        calc
          2*s = 2*(2^(i-1)*k) := by rw [hk]
          _ = (2^(i-1)*2)*k := by ac_rfl
    refine ⟨?_,ih (i+1) (2*s) hs' ht⟩
    have hhead : 2^(i-1) ∣ x+s := Nat.dvd_add hx hs
    simpa [boost] using hhead

theorem drainAligned (i j h : Nat) (us : List Nat)
    (hji : j≤i) (hh : 2^(j-1) ∣ h) (ha : alignedFrom i us) :
    alignedFrom j (drain h us).1 ∧
      2^(j+(drain h us).1.length-1) ∣ (drain h us).2 := by
  induction us generalizing i j h with
  | nil =>
    simp only [drain, List.length_nil, Nat.add_zero]
    exact ⟨trivial,hh⟩
  | cons u us ih =>
    rcases ha with ⟨hu,ht⟩
    have hpow : 2^(j-1) ∣ u :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j-1≤i-1)) hu
    by_cases hdel : u≤h
    · have hsum : 2^(j-1) ∣ h+u := Nat.dvd_add hh hpow
      have hi := ih (i+1) j (h+u) (by omega) hsum ht
      simpa [drain,hdel] using hi
    · have hsub : 2^(j-1) ∣ u-h := Nat.dvd_sub hpow hh
      have hdouble : 2^j ∣ 2*h := by
        by_cases hj : j=0
        · simp [hj]
        · have hj' : j=(j-1)+1 := by omega
          rw [hj',Nat.pow_succ]
          rcases hh with ⟨k,hk⟩
          refine ⟨k,?_⟩
          rw [hk]
          ac_rfl
      have hi := ih (i+1) (j+1) (2*h) (by omega) hdouble ht
      rcases hi with ⟨hout,hterm⟩
      have hlenEq : j+((drain (2*h) us).1.length+1) =
          (j+1)+(drain (2*h) us).1.length := by omega
      simp only [drain,ite_eq_right hdel,List.length_cons]
      refine ⟨⟨hsub,hout⟩,?_⟩
      rw [hlenEq]
      exact hterm

theorem stepAligned (xs : List Nat) (h : alignedFrom 0 xs) :
    alignedFrom 0 (step xs) := by
  rcases hA : drain 2 xs with ⟨as,A⟩
  rcases hB : drain 2 as with ⟨bs,B⟩
  have hA' := drainAligned 0 0 2 xs (by omega) (by simp) h
  have hAalign : alignedFrom 0 as := by simpa [hA] using hA'.1
  have hAdiv : 2^(as.length-1) ∣ A := by simpa [hA] using hA'.2
  have hB' := drainAligned 0 0 2 as (by omega) (by simp) hAalign
  have hBalign : alignedFrom 0 bs := by simpa [hB] using hB'.1
  have hBdiv : 2^(bs.length-1) ∣ B := by simpa [hB] using hB'.2
  have hlen : bs.length≤as.length := by
    have := drainLength as 2
    simpa [hB] using this
  have hAdiv' : 2^(bs.length-1) ∣ A :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hAdiv
  have hpow : 2^(bs.length-1) ∣ 2^bs.length := Nat.pow_dvd_pow 2 (by omega)
  have hghost : 2^(bs.length-1) ∣ 2^bs.length+A+B :=
    Nat.dvd_add (Nat.dvd_add hpow hAdiv') hBdiv
  have hboost : alignedFrom 0 (boost 1 bs) := alignedBoost 0 1 bs (by simp) hBalign
  have htail : alignedFrom (0+(boost 1 bs).length) [2^bs.length+A+B] := by
    rw [boostLength]
    simpa [alignedFrom, Nat.zero_add] using hghost
  simpa [step,hA,hB] using alignedAppend 0 (boost 1 bs) [2^bs.length+A+B] hboost htail

/-- Positivity of every normalized head value. -/
def positiveHeadFrom : List Nat → Prop
  | [] => True
  | u::us => 0<u ∧ positiveHeadFrom us

theorem drainPositive (h : Nat) (us : List Nat) (hp : positiveHeadFrom us) :
    positiveHeadFrom (drain h us).1 := by
  induction us generalizing h with
  | nil => trivial
  | cons u us ih =>
    rcases hp with ⟨hu,ht⟩
    by_cases hd : u≤h
    · simpa [drain,hd] using ih (h+u) ht
    · have hpos : 0<u-h := by omega
      have htail := ih (2*h) ht
      simpa [drain,hd] using (show positiveHeadFrom ((u-h)::(drain (2*h) us).1) from ⟨hpos,htail⟩)

theorem boostPositive (s : Nat) (us : List Nat) (hp : positiveHeadFrom us) :
    positiveHeadFrom (boost s us) := by
  induction us generalizing s with
  | nil => trivial
  | cons u us ih =>
    rcases hp with ⟨hu,ht⟩
    exact ⟨by omega,ih (2*s) ht⟩

theorem positiveAppend (xs ys : List Nat) (hx : positiveHeadFrom xs)
    (hy : positiveHeadFrom ys) : positiveHeadFrom (xs++ys) := by
  induction xs generalizing ys with
  | nil => simpa using hy
  | cons x xs ih =>
    rcases hx with ⟨h1,h2⟩
    exact ⟨h1,ih ys h2 hy⟩

theorem stepPositive (us : List Nat) (h : positiveHeadFrom us) :
    positiveHeadFrom (step us) := by
  rcases hA : drain 2 us with ⟨as,A⟩
  rcases hB : drain 2 as with ⟨bs,B⟩
  have ha : positiveHeadFrom as := by simpa [hA] using drainPositive 2 us h
  have hb : positiveHeadFrom bs := by simpa [hB] using drainPositive 2 as ha
  have hboost : positiveHeadFrom (boost 1 bs) := boostPositive 1 bs hb
  have hpow : 0<2^bs.length := Nat.pow_pos (by decide)
  have hghost : 0<2^bs.length+A+B := by omega
  have htail : positiveHeadFrom [2^bs.length+A+B] := ⟨hghost,trivial⟩
  simpa [step,hA,hB] using positiveAppend (boost 1 bs) [2^bs.length+A+B] hboost htail

/-- Repeated normalized tertiary head evolution. -/
def iterateStep : Nat → List Nat → List Nat
  | 0, us => us
  | n+1, us => iterateStep n (step us)

theorem iterateStepAligned (n : Nat) (us : List Nat) (h : alignedFrom 0 us) :
    alignedFrom 0 (iterateStep n us) := by
  induction n generalizing us with
  | zero => simpa [iterateStep] using h
  | succ n ih => exact ih (step us) (stepAligned us h)

theorem iterateStepPositive (n : Nat) (us : List Nat) (h : positiveHeadFrom us) :
    positiveHeadFrom (iterateStep n us) := by
  induction n generalizing us with
  | zero => simpa [iterateStep] using h
  | succ n ih => exact ih (step us) (stepPositive us h)

theorem initialAligned : alignedFrom 0 [5] := by simp [alignedFrom]
theorem initialPositive : positiveHeadFrom [5] := by simp [positiveHeadFrom]

/-- The P-run obtained by crossing a normalized Q-run 8*u-1 at positional scale B=2^i. -/
def secondaryP (i u : Nat) : Nat := 8*u - 2^(i+1)

theorem secondaryP_dvd (i u : Nat) (hu : 2^(i-1) ∣ u) :
    2^(i+1) ∣ secondaryP i u := by
  have h8 : 2^(i+1) ∣ 8*u := by
    by_cases hi : i=0
    · subst i
      refine ⟨4*u,?_⟩
      omega
    · have heq : 8*2^(i-1)=2^(i+2) := by
        calc
          8*2^(i-1) = 2^3*2^(i-1) := rfl
          _ = 2^(3+(i-1)) := by rw [←Nat.pow_add]
          _ = 2^(i+2) := by congr 1; omega
      have hm : 8*2^(i-1) ∣ 8*u := Nat.mul_dvd_mul_left 8 hu
      have hp : 2^(i+1) ∣ 8*2^(i-1) := by
        rw [heq]
        exact Nat.pow_dvd_pow 2 (by omega)
      exact Nat.dvd_trans hp hm
  simpa [secondaryP] using Nat.dvd_sub h8 (Nat.dvd_refl (2^(i+1)))

theorem secondaryP_pos_multiple (i u : Nat) (hu : 2^(i-1) ∣ u)
    (hp : 0 < secondaryP i u) :
    ∃ l : Nat, 0 < l ∧ secondaryP i u = l*(2^(i+1)) := by
  rcases secondaryP_dvd i u hu with ⟨l,hl⟩
  have hne : l≠0 := by
    intro hz
    rw [hz] at hl
    simp at hl
    omega
  exact ⟨l,Nat.pos_of_ne_zero hne,by simpa [Nat.mul_comm] using hl⟩

/-- Position-indexed P-runs produced from the normalized head values. -/
def secondaryPList (i : Nat) : List Nat → List Nat
  | [] => []
  | u::us => secondaryP i u :: secondaryPList (i+1) us

def secondaryPDivisibleFrom (i : Nat) : List Nat → Prop
  | [] => True
  | p::ps => 2^(i+1) ∣ p ∧ secondaryPDivisibleFrom (i+1) ps

theorem alignedSecondaryP (i : Nat) (us : List Nat) (h : alignedFrom i us) :
    secondaryPDivisibleFrom i (secondaryPList i us) := by
  induction us generalizing i with
  | nil => trivial
  | cons u us ih =>
    rcases h with ⟨hu,ht⟩
    exact ⟨secondaryP_dvd i u hu,ih (i+1) ht⟩

def positiveFrom : List Nat → Prop
  | [] => True
  | p::ps => 0<p ∧ positiveFrom ps

def positiveMultipleFrom (i : Nat) : List Nat → Prop
  | [] => True
  | p::ps => (∃ l : Nat, 0<l ∧ p=l*(2^(i+1))) ∧ positiveMultipleFrom (i+1) ps

theorem divisiblePositiveToMultiple (i : Nat) (ps : List Nat)
    (hd : secondaryPDivisibleFrom i ps) (hp : positiveFrom ps) :
    positiveMultipleFrom i ps := by
  induction ps generalizing i with
  | nil => trivial
  | cons p ps ih =>
    rcases hd with ⟨hdiv,ht⟩
    rcases hp with ⟨hpos,hpt⟩
    rcases hdiv with ⟨l,hl⟩
    have hne : l≠0 := by
      intro hz
      rw [hz] at hl
      simp at hl
      omega
    exact ⟨⟨l,Nat.pos_of_ne_zero hne,by simpa [Nat.mul_comm] using hl⟩,ih (i+1) ht hpt⟩

theorem alignedSecondaryP_positiveMultiple (i : Nat) (us : List Nat)
    (h : alignedFrom i us) (hp : positiveFrom (secondaryPList i us)) :
    positiveMultipleFrom i (secondaryPList i us) :=
  divisiblePositiveToMultiple i _ (alignedSecondaryP i us h) hp

theorem secondaryP_positive (i u : Nat) (hu : 2^(i-1) ∣ u) (hp : 0<u) :
    0 < secondaryP i u := by
  rcases hu with ⟨k,hk⟩
  by_cases hi : i=0
  · subst i
    simp only [Nat.zero_sub, Nat.pow_zero] at hk
    have hkpos : 0<k := by rw [hk] at hp; omega
    have hlt : 2<8*u := by rw [hk]; omega
    exact Nat.sub_pos_of_lt (by simpa [secondaryP] using hlt)
  · have hkpos : 0<k := by
      by_cases hk0 : k=0
      · have hu0 : u=0 := by simpa [hk0] using hk
        omega
      · omega
    have hpowdiv : 2^(i-1)≤u := by
      rw [hk]
      calc
        2^(i-1) = 2^(i-1)*1 := by omega
        _ ≤ 2^(i-1)*k := Nat.mul_le_mul_left _ (by omega)
    have heq : 8*2^(i-1)=2^(i+2) := by
      calc
        8*2^(i-1) = 2^3*2^(i-1) := rfl
        _ = 2^(3+(i-1)) := by rw [←Nat.pow_add]
        _ = 2^(i+2) := by congr 1; omega
    have hlt : 2^(i+1)<8*u := by
      calc
        2^(i+1)<2^(i+2) := by
          have hpowpos : 0<2^(i+1) := Nat.pow_pos (by decide)
          have hEq : 2^(i+2)=2^(i+1)*2 := by rw [Nat.pow_succ]
          rw [hEq]
          omega
        _ = 8*2^(i-1) := heq.symm
        _ ≤ 8*u := Nat.mul_le_mul_left 8 hpowdiv
    exact Nat.sub_pos_of_lt hlt

theorem positiveSecondaryPList (i : Nat) (us : List Nat)
    (ha : alignedFrom i us) (hp : positiveHeadFrom us) :
    positiveFrom (secondaryPList i us) := by
  induction us generalizing i with
  | nil => trivial
  | cons u us ih =>
    rcases ha with ⟨hu,ht⟩
    rcases hp with ⟨hup,htp⟩
    exact ⟨secondaryP_positive i u hu hup,ih (i+1) ht htp⟩

theorem alignedSecondaryP_positiveMultiple_of_headPositive (i : Nat) (us : List Nat)
    (ha : alignedFrom i us) (hp : positiveHeadFrom us) :
    positiveMultipleFrom i (secondaryPList i us) := by
  exact divisiblePositiveToMultiple i _ (alignedSecondaryP i us ha)
    (positiveSecondaryPList i us ha hp)

theorem iterateHeadPositiveMultiple (n : Nat) :
    positiveMultipleFrom 0 (secondaryPList 0 (iterateStep n [5])) := by
  apply alignedSecondaryP_positiveMultiple_of_headPositive
  · exact iterateStepAligned n [5] initialAligned
  · exact iterateStepPositive n [5] initialPositive

#print axioms stepAligned
#print axioms iterateStepAligned
#print axioms secondaryP_dvd
#print axioms secondaryP_pos_multiple
#print axioms alignedSecondaryP
#print axioms alignedSecondaryP_positiveMultiple
#print axioms iterateHeadPositiveMultiple

end F421TertiaryHead

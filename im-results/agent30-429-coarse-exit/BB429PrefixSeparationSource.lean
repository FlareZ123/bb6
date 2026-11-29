import BB429PrefixSeparation
import BB429TripleFilter

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

private theorem weight_bounds (r : Nat) : 1≤weight r ∧ weight r≤2 := by
  unfold weight
  split <;> decide

private theorem zero_value_cost (ds : List Bool) (r : Nat) (n : Int)
    (h : value ds=0) : count r ds=0 ∧ lowSum r n ds=0 := by
  induction ds generalizing r n with
  | nil => simp [count,lowSum]
  | cons b bs ih =>
    have hv := (value_range bs).1
    cases b
    · have he : value bs=0 := by simp [value] at h; omega
      obtain ⟨hc,hs⟩ := ih (r+1) n he
      simp [count,lowSum,hc,hs]
    · simp [value] at h
      omega

/-- Significant digit count bound, independent of arbitrary high zero padding. -/
theorem count_of_value_lt_power (ds : List Bool) (r n : Nat)
    (h : value ds < (4:Int)^n) : 0≤count r ds ∧ count r ds≤2*(n:Int) := by
  induction n generalizing r ds with
  | zero =>
    have hv := (value_range ds).1
    have hz : value ds=0 := by simp at h; omega
    simp [(zero_value_cost ds r 0 hz).1]
  | succ n ih =>
    cases ds with
    | nil => simp [count]; omega
    | cons b bs =>
      have hb : value bs < (4:Int)^n := by
        rw [Int.pow_succ] at h
        cases b <;> simp [value] at h <;> omega
      have hh := ih bs (r+1) hb
      have hw := weight_bounds r
      cases b <;> simp [count] <;> omega

/-- Each nonzero second digit has cost at most 42e+69 if the highest
    possible position is e, even when the list contains high zero padding. -/
theorem lowSum_of_value_lt_power (ds : List Bool) (r n e : Nat) (a : Int)
    (h : value ds < (4:Int)^n) (hr : r+n≤e+1)
    (ha : 0≤a) (hb : a+2*(n:Int)≤2*((e:Int)+1)) :
    0≤lowSum r a ds ∧ lowSum r a ds≤(42*(e:Int)+69)*value ds := by
  induction n generalizing ds r a with
  | zero =>
    have hv := (value_range ds).1
    have hz : value ds=0 := by simp at h; omega
    simp [(zero_value_cost ds r a hz).2,hz]
  | succ n ih =>
    cases ds with
    | nil => simp [lowSum,value]
    | cons b bs =>
      have hv : value bs < (4:Int)^n := by
        rw [Int.pow_succ] at h
        cases b <;> simp [value] at h <;> omega
      have hw := weight_bounds r
      cases b
      · have hh := ih bs (r+1) a hv (by omega) ha (by omega)
        simp [lowSum,value]
        constructor <;> grind +ring
      · have hh := ih bs (r+1) (a+weight r) hv (by omega) (by omega) (by omega)
        have hc : 0≤secondCost r ∧ secondCost r+12*(a+weight r)≤42*(e:Int)+69 := by
          unfold secondCost
          split <;> omega
        simp [lowSum,value]
        constructor <;> grind +ring


/-- Affine error constant at significant second-word exponent e. -/
def gapLmax (c N Q : Int) (e : Nat) : Int := 9*c*c+6*Q+c*(23+4*N+8*((e:Int)+1))
def gapError (c N Q : Int) (e : Nat) : Int := 81+4*gapLmax c N Q e+75*c+c*(42*(e:Int)+69)

private theorem numerator_error (c B L P S Lmax : Int)
    (hc : 0≤c) (hb : 1≤B) (hL : -Lmax≤L) (hL' : L≤Lmax)
    (hP : 0≤P) (hP' : P≤S*B) (hS : 0≤S) :
    let E := 81+4*Lmax+75*c+c*S
    243*B*B-numerator c L B P≤E*B ∧ numerator c L B P-243*B*B≤E*B := by
  dsimp [numerator]
  have hL0 : 0≤Lmax := by omega
  have hl1 := Int.mul_le_mul_of_nonneg_right hL (by omega : 0≤3*B+1)
  have hl2 := Int.mul_le_mul_of_nonneg_right hL' (by omega : 0≤3*B+1)
  have hl3 := Int.mul_le_mul_of_nonneg_left hb hL0
  have hc1 := Int.mul_le_mul_of_nonneg_left hb hc
  have hp1 := Int.mul_le_mul_of_nonneg_left hP hc
  have hp2 := Int.mul_le_mul_of_nonneg_left hP' hc
  have hn := Int.mul_nonneg hc (Int.mul_nonneg hS (show 0≤B by omega))
  constructor <;> grind +ring

/-- Direct two-sided error bound for the actual scale-free numerator. -/
theorem numList_gap_error (c N Q : Int) (e : Nat) (bs : List Bool)
    (hc : 0≤c) (hN : 0≤N) (hQ : 0≤Q)
    (hB : 1≤value bs) (hBhi : value bs<4^(e+1)) :
    let B := value bs
    let E := gapError c N Q e
    let F := numList c N Q (count 0 bs) bs
    0≤E ∧ 243*B*B-F≤E*B ∧ F-243*B*B≤E*B := by
  dsimp
  let B := value bs
  let M := count 0 bs
  let P := lowSum 0 0 bs
  let L := ell c N Q M
  let Lmax := gapLmax c N Q e
  let S := 42*(e:Int)+69
  let E := gapError c N Q e
  change 0≤E ∧ 243*B*B-numerator c L B P≤E*B ∧ numerator c L B P-243*B*B≤E*B
  have hM := count_of_value_lt_power bs 0 (e+1) hBhi
  have hP := lowSum_of_value_lt_power bs 0 (e+1) e 0 hBhi (by omega) (by decide) (by omega)
  change 0≤M ∧ M≤2*((e+1:Nat):Int) at hM
  change 0≤P ∧ P≤S*B at hP
  have hcc : 0≤c*c := Int.mul_nonneg hc hc
  have hClo : c*(23-4*N+4*M) ≥ -c*(23+4*N+8*((e:Int)+1)) := by
    have hh := Int.mul_le_mul_of_nonneg_left (show -(23+4*N+8*((e:Int)+1))≤23-4*N+4*M by omega) hc
    grind +ring
  have hChi : c*(23-4*N+4*M) ≤ c*(23+4*N+8*((e:Int)+1)) := by
    exact Int.mul_le_mul_of_nonneg_left (by omega) hc
  have hC0 : 0≤c*(23+4*N+8*((e:Int)+1)) := Int.mul_nonneg hc (by omega)
  have hClo' : -(c*(23+4*N+8*((e:Int)+1)))≤c*(23-4*N+4*M) := by grind +ring
  have hL : -Lmax≤L ∧ L≤Lmax := by
    dsimp [L,Lmax,ell,gapLmax]
    have hp : 0≤9*c*c := by grind +ring
    have hn : -9*c*c= -(9*c*c) := by grind +ring
    constructor <;> omega
  have hL0 : 0≤Lmax := by omega
  have hS : 0≤S := by dsimp [S]; omega
  have hcS : 0≤c*S := Int.mul_nonneg hc hS
  have hE0 : 0≤E := by dsimp [E,gapError]; change 0≤81+4*Lmax+75*c+c*S; omega
  exact ⟨hE0,numerator_error c B L P S Lmax hc hB hL.1 hL.2 hP.1 hP.2 hS⟩

/-- The actual value convention coincides with the generic interval checker. -/
theorem lowValue_eq_value (bs : List Bool) : lowValue bs=value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [lowValue,value,digit,ih]

/-- Power-exponent form of the generic interval exclusion, directly over
    numList with arbitrary high-zero padding and a certified affine budget. -/
theorem numList_no_third_high (c N Q g h : Int) (k e n : Nat) (bs ds : List Bool)
    (hc : 12*(4:Int)^k≤c) (hc' : c≤17*(4:Int)^k)
    (hN : 0≤N) (hQ : 0≤Q) (hh : 0<h)
    (hB : (4:Int)^e≤value bs) (hBhi : value bs<4^(e+1))
    (hn : n≤e) (hj : n+k+2≤2*e)
    (hcert : separated (4^k) c g h n 1 1 1=true)
    (hrel : 100*gapError c N Q e≤243*4^e)
    (hgap : 8*4^k*gapError c N Q e*h<81*4^e*g) :
    numList c N Q (count 0 bs) bs ≠ 216*c*value ds := by
  let A : Int := 4^k
  let H : Int := 4^e
  let j : Nat := 2*e-k-2
  let F := numList c N Q (count 0 bs) bs
  let E := gapError c N Q e
  have hA : 0<A := Int.pow_pos (by decide)
  have hH : 0<H := Int.pow_pos (by decide)
  have hB0 : 1≤value bs := by change H≤value bs at hB; omega
  obtain ⟨hE,hlo,hhi⟩ := numList_gap_error c N Q e bs (by omega) hN hQ hB0 hBhi
  change 0≤E at hE
  change 243*value bs*value bs-F≤E*value bs at hlo
  change F-243*value bs*value bs≤E*value bs at hhi
  have hhrel : 100*E≤243*value bs := by change 100*E≤243*H at hrel; omega
  have hprod := Int.mul_le_mul_of_nonneg_right hhrel (show 0≤value bs by omega)
  have hrel1 : 99*243*(value bs*value bs)≤100*F := by grind +ring
  have hrel2 : 100*F≤101*243*(value bs*value bs) := by grind +ring
  have hscale : H*H=16*A*4^j := by
    have he : e+e=2+k+j := by dsimp [j]; omega
    dsimp [H,A]
    rw [←Int.pow_add,he,Int.pow_add,Int.pow_add]
    rfl
  rw [←lowValue_eq_value bs] at hB hBhi hB0 hlo hhi hrel1 hrel2
  rw [←lowValue_eq_value ds]
  apply all_words_no_third A c F E g h n j bs ds hA hc hc' hh hE (by omega) hcert
  · intro xs hx
    have hl := leading_bounds xs
    rw [←hx] at hl
    have hpos : 0<(4:Int)^xs.length := Int.pow_pos (by decide)
    have hBhi' : lowValue bs<4*H := by rw [Int.pow_succ] at hBhi; dsimp [H]; omega
    have he := leading_power_unique (lowValue bs) xs.length e hl.1 (by omega) hB hBhi'
    rw [he]
    exact ⟨hn,hscale,hgap⟩
  · dsimp [j]; omega
  · exact hrel1
  · exact hrel2
  · exact hlo
  · exact hhi

/-- Affine error grows by a fixed 74c per additional significant digit. -/
theorem gapError_succ (c N Q : Int) (e : Nat) :
    gapError c N Q (e+1)=gapError c N Q e+74*c := by
  unfold gapError gapLmax
  push_cast
  grind +ring

private theorem gapError_step (c N Q : Int) (e : Nat)
    (hc : 0≤c) (hN : 0≤N) (hQ : 0≤Q) :
    gapError c N Q (e+1)≤4*gapError c N Q e := by
  rw [gapError_succ]
  have hh : 0≤gapLmax c N Q e := by
    unfold gapLmax
    have h1 : 0≤9*c*c := Int.mul_nonneg (by omega) hc
    have h2 : 0≤c*(23+4*N+8*((e:Int)+1)) := Int.mul_nonneg hc (by omega)
    omega
  have hp : 0≤c*(42*(e:Int)+69) := Int.mul_nonneg hc (by omega)
  unfold gapError
  omega

/-- Once both explicit budgets hold at one cutoff, they hold forever. -/
theorem gap_budget_propagates (c N Q g h : Int) (k cut e : Nat)
    (hc : 0≤c) (hN : 0≤N) (hQ : 0≤Q) (hh : 0<h) (he : cut≤e)
    (hrel : 100*gapError c N Q cut≤243*4^cut)
    (hgap : 8*4^k*gapError c N Q cut*h<81*4^cut*g) :
    100*gapError c N Q e≤243*4^e ∧ 8*4^k*gapError c N Q e*h<81*4^e*g := by
  have hh' (d : Nat) : 100*gapError c N Q (cut+d)≤243*4^(cut+d) ∧
      8*4^k*gapError c N Q (cut+d)*h<81*4^(cut+d)*g := by
    induction d with
    | zero => simpa using And.intro hrel hgap
    | succ d ih =>
      have hstep := gapError_step c N Q (cut+d) hc hN hQ
      have hp : 0<(4:Int)^k := Int.pow_pos (by decide)
      have h1 := Int.mul_le_mul_of_nonneg_left hstep (show 0≤8*(4:Int)^k by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0≤h by omega)
      rw [show cut+(d+1)=cut+d+1 by omega, Int.pow_succ]
      constructor <;> grind +ring
  have h := hh' (e-cut)
  rw [show cut+(e-cut)=e by omega] at h
  exact h

/-- Full unbounded high-word exclusion from a single finite cover and two
    numeric cutoff inequalities. No significant-length premise is needed. -/
theorem numList_no_third_from_cutoff (c N Q g h : Int) (k cut n : Nat) (bs ds : List Bool)
    (hc : 12*(4:Int)^k≤c) (hc' : c≤17*(4:Int)^k)
    (hN : 0≤N) (hQ : 0≤Q) (hh : 0<h)
    (hB : (4:Int)^cut≤value bs) (hn : n≤cut) (hj : n+k+2≤2*cut)
    (hcert : separated (4^k) c g h n 1 1 1=true)
    (hrel : 100*gapError c N Q cut≤243*4^cut)
    (hgap : 8*4^k*gapError c N Q cut*h<81*4^cut*g) :
    numList c N Q (count 0 bs) bs ≠ 216*c*value ds := by
  have hpow : 0<(4:Int)^cut := Int.pow_pos (by decide)
  have hA : 0<(4:Int)^k := Int.pow_pos (by decide)
  have hbpos : 0<lowValue bs := by rw [lowValue_eq_value]; omega
  obtain ⟨xs,hx⟩ := positive_repr bs hbpos
  let e := xs.length
  have hl := leading_bounds xs
  rw [←hx,lowValue_eq_value] at hl
  change (4:Int)^e≤value bs ∧ 3*value bs≤4*(4:Int)^e at hl
  have hp : 0<(4:Int)^e := Int.pow_pos (by decide)
  have hu : value bs<4^(e+1) := by rw [Int.pow_succ]; omega
  have he : cut≤e := by
    by_cases hlt : cut≤e
    · exact hlt
    have hpow' : (4:Int)^(e+1)≤4^cut := by
      have h := Nat.pow_le_pow_right (by decide : 0<4) (show e+1≤cut by omega)
      exact_mod_cast h
    omega
  obtain ⟨hr,hg⟩ := gap_budget_propagates c N Q g h k cut e (by omega) hN hQ hh he hrel hgap
  exact numList_no_third_high c N Q g h k e n bs ds hc hc' hN hQ hh hl.1 hu (by omega) (by omega) hcert hr hg

#print axioms count_of_value_lt_power
#print axioms lowSum_of_value_lt_power
#print axioms numList_gap_error
#print axioms numList_no_third_high
#print axioms gap_budget_propagates
#print axioms numList_no_third_from_cutoff
end BB429.DoubleResonance

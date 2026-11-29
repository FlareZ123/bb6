import BB429DoubleResonance
namespace BB429.DoubleResonance

/-- All finite base-four 0/1 words below a power of four lie below
    one third of that power. Arbitrary leading zero padding is allowed. -/
theorem cantor_power_gap (n : Nat) (ds : List Bool)
    (h : value ds < (4:Int)^n) : 3*value ds < (4:Int)^n := by
  induction n generalizing ds with
  | zero =>
    have hv : 0≤value ds := by
      induction ds with
      | nil => simp [value]
      | cons b bs ih => cases b <;> simp [value] <;> omega
    simp at h ⊢
    omega
  | succ n ih =>
    cases ds with
    | nil => simp [value]; exact Int.pow_pos (by decide)
    | cons b bs =>
      rw [Int.pow_succ] at h ⊢
      cases b <;> simp [value] at h ⊢ <;>
        have hb : value bs < (4:Int)^n := by omega
      all_goals have ht := ih bs hb
      all_goals omega

/-- Leading-gap exclusion. A=4^k, H=4^ell, J=4^(2ell-k-2).
    First complementary word has leading digits 10 when k>=1, giving
    12A<=c<=53A/4; a single leading digit at k=0 also fits. The second
    word is any base-four 0/1 word in [H,4H/3]. If the exact numerator
    is within 1% of 243B^2, then no third Cantor word exists. -/
theorem leading_gap_no_third (c B F A H : Int) (j : Nat)
    (ha : 0<A) (hh : 0<H) (hc : 12*A≤c) (hc' : 4*c≤53*A)
    (hb : H≤B) (hb' : 3*B≤4*H)
    (hscale : H*H=16*A*(4:Int)^j)
    (hlo : 99*243*(B*B)≤100*F)
    (hhi : 100*F≤101*243*(B*B)) :
    ∀ ds : List Bool, F≠216*c*value ds := by
  intro ds he
  let J : Int := 4^j
  have hJ : 0<J := Int.pow_pos (by decide)
  have hAJ : 0<A*J := Int.mul_pos ha hJ
  have hcJ := Int.mul_le_mul_of_nonneg_right hc (by omega : 0≤J)
  have hcJ' := Int.mul_le_mul_of_nonneg_right hc' (by omega : 0≤J)
  have hb2 : H*H≤B*B := Int.mul_le_mul hb hb (by omega) (by omega)
  have hb2' := Int.mul_le_mul hb' hb' (by omega : 0≤3*B) (by omega : 0≤4*H)
  change H*H=16*A*J at hscale
  have hlower : 4*c*J < 3*c*value ds := by
    rw [he] at hlo
    grind +ring
  have hupper : c*value ds < 4*c*J := by
    rw [he] at hhi
    grind +ring
  have hp : 0<c := by omega
  have h1 : 4*J < 3*value ds := by
    by_cases hn : 4*J < 3*value ds
    · exact hn
    · have hu := Int.mul_le_mul_of_nonneg_left (show 3*value ds≤4*J by omega) (by omega : 0≤c)
      grind +ring
  have h2 : value ds < 4*J := by
    by_cases hn : value ds < 4*J
    · exact hn
    · have hu := Int.mul_le_mul_of_nonneg_left (show 4*J≤value ds by omega) (by omega : 0≤c)
      grind +ring
  have hgap := cantor_power_gap (j+1) ds (by rw [Int.pow_succ]; dsimp [J] at h2; omega)
  rw [Int.pow_succ] at hgap
  dsimp [J] at h1
  omega

/-- Explicit sufficient budget for the relative-error premise, using the
    exact numerator and a linear upper bound on its lower-order digit cost. -/
theorem leading_gap_error_budget (c B L P S Lmax : Int)
    (hc : 0≤c) (hb : 1≤B) (hL : -Lmax≤L) (hL' : L≤Lmax)
    (hP : 0≤P) (hP' : P≤S*B)
    (hbudget : 100*(81+4*Lmax+75*c+c*S)≤243*B) :
    let F := (3*B+1)*(81*B+L)-75*c-c*P
    99*243*(B*B)≤100*F ∧ 100*F≤101*243*(B*B) := by
  dsimp
  have hl1 := Int.mul_le_mul_of_nonneg_right hL (by omega : 0≤3*B+1)
  have hl2 := Int.mul_le_mul_of_nonneg_right hL' (by omega : 0≤3*B+1)
  have hl3 := Int.mul_le_mul_of_nonneg_left hb (by omega : 0≤Lmax)
  have hc1 := Int.mul_le_mul_of_nonneg_left hb hc
  have hp1 := Int.mul_le_mul_of_nonneg_left hP hc
  have hp2 := Int.mul_le_mul_of_nonneg_left hP' hc
  have hbudget' := Int.mul_le_mul_of_nonneg_right hbudget (by omega : 0≤B)
  constructor <;> grind +ring

#print axioms leading_gap_error_budget
#print axioms cantor_power_gap
#print axioms leading_gap_no_third
end BB429.DoubleResonance

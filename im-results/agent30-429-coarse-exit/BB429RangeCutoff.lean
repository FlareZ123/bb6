import BB429PrefixRange

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

/-- Upper bound on the first weighted digit cost, uniform over padding. -/
theorem firstSum_significant_bound (ds : List Bool) (r n k : Nat)
    (hv : value ds<4^n) (hr : r+n≤k+1) :
    0≤firstSum r ds ∧ firstSum r ds≤(60*(k:Int)+70)*value ds := by
  induction n generalizing ds r with
  | zero =>
    have hzero : value ds=0 := by have h:0≤value ds := (value_range ds).1; simp at hv; omega
    have hz : ∀ r, firstSum r ds=0 := by
      induction ds with
      | nil => intro r; rfl
      | cons b bs ih =>
        intro r
        have hnon := (value_range bs).1
        cases b
        · simp [value] at hzero
          have hzero' : value bs=0 := by omega
          have hsmall : value bs<(4:Int)^0 := by simp [hzero']
          simp [firstSum,ih hsmall hzero' (r+1)]
        · simp [value] at hzero; omega
    simp [hz,hzero]
  | succ n ih =>
    cases ds with
    | nil => simp [firstSum,value]
    | cons b bs =>
      have htail : value bs<4^n := by
        rw [Int.pow_succ] at hv
        cases b <;> simp [value] at hv <;> omega
      have hcost := ih bs (r+1) htail (by omega)
      have hcount := count_of_value_lt_power bs (r+1) n htail
      have hlocal : 0≤firstCost r+12*count (r+1) bs ∧
          firstCost r+12*count (r+1) bs≤60*(k:Int)+70 := by
        unfold firstCost
        split <;> omega
      cases b <;> simp [firstSum,value] <;> constructor <;> grind +ring

private theorem nat_succ_le_pow4 (k : Nat) : (k:Int)+1≤(4:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ,Int.natCast_succ]; omega

/-- A quadratic envelope for the entire third-resonance error. The
    first exponent k is arbitrary and the second cutoff is 2k+b. -/
theorem range_error_bound (C : List Bool) (k b : Nat)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k) :
    gapError (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (2*k+b)
      ≤ (22000+1300*(b:Int))*((4:Int)^k)^2 := by
  let A : Int := 4^k
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  have hA : 1≤A := Int.pow_pos (by decide)
  have hAk : (k:Int)+1≤A := nat_succ_le_pow4 k
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hcount := count_of_value_lt_power C 0 (k+1) hcv
  have hfirst := firstSum_significant_bound C 0 (k+1) k hcv (by omega)
  change 0≤N ∧ N≤2*((k+1:Nat):Int) at hcount
  have hN : 0≤N ∧ N≤2*A := by omega
  have hc : 0≤c ∧ c≤17*A := by dsimp [c]; change A≤value C at hC; change 3*value C≤4*A at hC'; omega
  have hCA : value C≤2*A := by change 3*value C≤4*A at hC'; omega
  have hCA0 : 0≤value C := (value_range C).1
  have hA2 : A≤A*A := by have h:=Int.mul_le_mul_of_nonneg_left hA (by omega : 0≤A); simpa using h
  have hA2' : 1≤A*A := by omega
  have hfirst' : firstSum 0 C≤140*(A*A) := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show 60*(k:Int)+70≤70*A by omega) hCA0
    have h2 := Int.mul_le_mul_of_nonneg_left hCA (show 0≤70*A by omega)
    grind +ring
  have hQ : 0≤Q ∧ Q≤142*(A*A) := by dsimp [Q]; omega
  have hc2 : c*c≤289*(A*A) := by
    have h:=Int.mul_le_mul hc.2 hc.2 hc.1 (show 0≤17*A by omega)
    grind +ring
  have hE : 0≤268+16*N+74*((2*k+b:Nat):Int) := by omega
  have hE' : 268+16*N+74*((2*k+b:Nat):Int)≤(448+74*(b:Int))*A := by
    have h := Int.mul_le_mul_of_nonneg_left hA (show 0≤268+74*(b:Int) by omega)
    push_cast
    grind +ring
  have hEprod := Int.mul_le_mul hc.2 hE' hE (by omega)
  have hex : gapError c N Q (2*k+b)=81+36*c*c+24*Q+c*(268+16*N+74*((2*k+b:Nat):Int)) := by
    unfold gapError gapLmax
    push_cast
    grind +ring
  change gapError c N Q (2*k+b)≤(22000+1300*(b:Int))*A^2
  rw [hex]
  have hbA : 0≤(b:Int)*(A*A) := Int.mul_nonneg (by omega) (by omega)
  grind +ring

/-- Parameter-uniform cutoff for all first words in a certified range.
    A fixed b satisfying the two tiny numeric inequalities suffices at
    every k: the necessary significant second exponent is 2k+b. -/
theorem range_uniform_cutoff (C bs ds : List Bool) (T L U g h : Int) (k b n : Nat)
    (hT : 0<T) (hh : 0<h) (hg : 0<g)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hL : (4:Int)^k*L≤(1+12*value C)*T)
    (hU : (1+12*value C)*T≤(4:Int)^k*U)
    (hB : (4:Int)^(2*k+b)≤value bs) (hn : n≤b) (hb : 2≤b)
    (hcert : rangeSeparated T L U g h n 1 1 1=true)
    (hrel : 100*(22000+1300*(b:Int))≤243*4^b)
    (hgap : 8*(22000+1300*(b:Int))*(T*h)<81*4^b*g) :
    numList (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (count 0 bs) bs ≠ 216*(1+12*value C)*value ds := by
  let A : Int := 4^k
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  let E := gapError c N Q (2*k+b)
  have hA : 1≤A := Int.pow_pos (by decide)
  have hc : 12*A≤c ∧ c≤17*A := by dsimp [c]; change A≤value C at hC; change 3*value C≤4*A at hC'; omega
  have hv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; change 3*value C≤4*A at hC'; omega
  have hn0 : 0≤N := (count_of_value_lt_power C 0 (k+1) hv).1
  have hq0 : 0≤Q := by dsimp [Q]; have h := (firstSum_significant_bound C 0 (k+1) k hv (by omega)).1; omega
  have hE : E≤(22000+1300*(b:Int))*A^2 := range_error_bound C k b hC hC'
  have hpow : (4:Int)^(2*k+b)=A^2*4^b := by
    rw [Int.pow_add,Nat.mul_comm 2 k,Int.pow_mul]
  have hA2 : 0<A^2 := Int.pow_pos (by omega)
  have hr := Int.mul_le_mul_of_nonneg_right hrel (show 0≤A^2 by omega)
  have hE1 := Int.mul_le_mul_of_nonneg_left hE (show (0:Int)≤100 by decide)
  have hrel' : 100*E≤243*(4:Int)^(2*k+b) := by rw [hpow]; grind +ring
  have hg' := Int.mul_lt_mul_of_pos_right hgap hA2
  have hE2 := Int.mul_le_mul_of_nonneg_left hE (show 0≤8*(T*h) by repeat (first | omega | apply Int.mul_nonneg))
  have hgap' : 8*E*(T*h)<81*(4:Int)^(2*k+b)*g := by rw [hpow]; grind +ring
  exact numList_no_third_range c N Q T L U g h k (2*k+b) n bs ds hT hh hc.1 hc.2 hL hU hn0 hq0 hB (by omega) (by omega) hcert hrel' hgap'

#print axioms firstSum_significant_bound
#print axioms range_error_bound
#print axioms range_uniform_cutoff
end BB429.DoubleResonance

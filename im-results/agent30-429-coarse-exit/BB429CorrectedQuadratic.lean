import BB429RangeRoster

namespace BB429.DoubleResonance

/-- Keep the c²B term exactly rather than charging it to the error. -/
def correctedMain (c B : Int) : Int := 243*B*B-27*c*c*B

def correctedLmax (c N Q : Int) (e : Nat) : Int := 6*Q+c*(23+4*N+8*((e:Int)+1))
def correctedError (c N Q : Int) (e : Nat) : Int := 81+4*correctedLmax c N Q e+84*c+c*(42*(e:Int)+69)

private theorem corrected_numerator_error (c B L P S Lmax : Int)
    (hc : 0≤c) (hb : 1≤B) (hbc : c≤B) (hL : -Lmax≤L) (hL' : L≤Lmax)
    (hP : 0≤P) (hP' : P≤S*B) (hS : 0≤S) :
    let E := 81+4*Lmax+84*c+c*S
    correctedMain c B-numerator c (L-9*c*c) B P≤E*B ∧
      numerator c (L-9*c*c) B P-correctedMain c B≤E*B := by
  dsimp [numerator,correctedMain]
  have hL0 : 0≤Lmax := by omega
  have hl1 := Int.mul_le_mul_of_nonneg_right hL (by omega : 0≤3*B+1)
  have hl2 := Int.mul_le_mul_of_nonneg_right hL' (by omega : 0≤3*B+1)
  have hl3 := Int.mul_le_mul_of_nonneg_left hb hL0
  have hc1 := Int.mul_le_mul_of_nonneg_left hb hc
  have hc2 := Int.mul_le_mul_of_nonneg_left hbc hc
  have hcc := Int.mul_nonneg hc hc
  have hp1 := Int.mul_le_mul_of_nonneg_left hP hc
  have hp2 := Int.mul_le_mul_of_nonneg_left hP' hc
  have hn := Int.mul_nonneg hc (Int.mul_nonneg hS (show 0≤B by omega))
  constructor <;> grind +ring

/-- The corrected source numerator error is linear in c, Q and c times
    the significant word lengths, instead of containing c². -/
theorem numList_corrected_error (c N Q : Int) (e : Nat) (bs : List Bool)
    (hc : 0≤c) (hN : 0≤N) (hQ : 0≤Q)
    (hB : 1≤value bs) (hcB : c≤value bs) (hBhi : value bs<4^(e+1)) :
    let B := value bs
    let E := correctedError c N Q e
    let F := numList c N Q (count 0 bs) bs
    0≤E ∧ correctedMain c B-F≤E*B ∧ F-correctedMain c B≤E*B := by
  dsimp
  let B := value bs
  let M := count 0 bs
  let P := lowSum 0 0 bs
  let L := 6*Q+c*(23-4*N+4*M)
  let Lmax := correctedLmax c N Q e
  let S := 42*(e:Int)+69
  let E := correctedError c N Q e
  have hF : numList c N Q (count 0 bs) bs=numerator c (L-9*c*c) B P := by unfold numList ell; dsimp [L,M,B,P]; congr 1; grind +ring
  rw [hF]
  change 0≤E ∧ correctedMain c B-numerator c (L-9*c*c) B P≤E*B ∧ numerator c (L-9*c*c) B P-correctedMain c B≤E*B
  have hM := count_of_value_lt_power bs 0 (e+1) hBhi
  have hP := lowSum_of_value_lt_power bs 0 (e+1) e 0 hBhi (by omega) (by decide) (by omega)
  change 0≤M ∧ M≤2*((e+1:Nat):Int) at hM
  change 0≤P ∧ P≤S*B at hP
  have hClo : c*(23-4*N+4*M) ≥ -c*(23+4*N+8*((e:Int)+1)) := by
    have hh := Int.mul_le_mul_of_nonneg_left (show -(23+4*N+8*((e:Int)+1))≤23-4*N+4*M by omega) hc
    grind +ring
  have hChi : c*(23-4*N+4*M) ≤ c*(23+4*N+8*((e:Int)+1)) := by
    exact Int.mul_le_mul_of_nonneg_left (by omega) hc
  have hC0 : 0≤c*(23+4*N+8*((e:Int)+1)) := Int.mul_nonneg hc (by omega)
  have hClo' : -(c*(23+4*N+8*((e:Int)+1)))≤c*(23-4*N+4*M) := by grind +ring
  have hL : -Lmax≤L ∧ L≤Lmax := by dsimp [L,Lmax,correctedLmax]; constructor <;> omega
  have hL0 : 0≤Lmax := by omega
  have hS : 0≤S := by dsimp [S]; omega
  have hcS : 0≤c*S := Int.mul_nonneg hc hS
  have hE0 : 0≤E := by dsimp [E,correctedError]; change 0≤81+4*Lmax+84*c+c*S; omega
  exact ⟨hE0,corrected_numerator_error c B L P S Lmax hc hB hcB hL.1 hL.2 hP.1 hP.2 hS⟩

/-- Uniform first-word bound with no c² term: the corrected error is at
    most 4^k times a linear function of the significant exponents. -/
theorem corrected_error_bound (C : List Bool) (k e : Nat)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k) :
    correctedError (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) e
      ≤ (3500*(k:Int)+1300*(e:Int)+8800)*4^k := by
  let A : Int := 4^k
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  have hA : 1≤A := Int.pow_pos (by decide)
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; change 3*value C≤4*A at hC'; omega
  have hcount := count_of_value_lt_power C 0 (k+1) hcv
  have hfirst := firstSum_significant_bound C 0 (k+1) k hcv (by omega)
  change 0≤N ∧ N≤2*((k+1:Nat):Int) at hcount
  have hc : 0≤c ∧ c≤17*A := by dsimp [c]; change A≤value C at hC; change 3*value C≤4*A at hC'; omega
  have hCA : value C≤2*A := by change 3*value C≤4*A at hC'; omega
  have hfirst' : firstSum 0 C≤(120*(k:Int)+140)*A := by
    have hh := Int.mul_le_mul_of_nonneg_left hCA (show 0≤60*(k:Int)+70 by omega)
    grind +ring
  have hN : N≤2*((k:Int)+1)*A := by
    have h := Int.mul_le_mul_of_nonneg_left hA (show 0≤2*((k:Int)+1) by omega)
    grind +ring
  have hQ : 0≤Q ∧ Q≤(122*(k:Int)+142)*A := by dsimp [Q]; constructor <;> grind +ring
  have hL : 0≤277+16*N+74*(e:Int) := by omega
  have hL' : 277+16*N+74*(e:Int)≤309+32*(k:Int)+74*(e:Int) := by omega
  have hp := Int.mul_le_mul hc.2 hL' hL (by omega)
  have hex : correctedError c N Q e=81+24*Q+c*(277+16*N+74*(e:Int)) := by unfold correctedError correctedLmax; grind +ring
  change correctedError c N Q e≤(3500*(k:Int)+1300*(e:Int)+8800)*A
  rw [hex]
  have hkA := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤A by omega)
  have heA := Int.mul_nonneg (show 0≤(e:Int) by omega) (show 0≤A by omega)
  grind +ring

#print axioms numList_corrected_error
#print axioms corrected_error_bound
end BB429.DoubleResonance

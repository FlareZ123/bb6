import BB429CorrectedCover
import BB429CorrectedThreshold

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

/-- Exact comparable-scale exclusion for the original numerator. The
    significant second exponent is exactly 2k+b, not merely bounded below. -/
theorem corrected_range_no_third (C bs ds : List Bool) (T L U g h : Int)
    (k b n : Nat) (hT : 0<T) (hh : 0<h) (hL : 0≤L) (hU : U≤17*T)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hzl : (4:Int)^k*L≤(1+12*value C)*T)
    (hzu : (1+12*value C)*T≤(4:Int)^k*U)
    (hB : (4:Int)^(2*k+b)≤value bs) (hBhi : value bs<4^(2*k+b+1))
    (hb : 3≤b) (hn : n≤2*k+b) (hj : n+2≤3*k+2*b)
    (hcert : correctedSeparated (4^b) T L U g h n 1 1 1=true)
    (hrel : 100*correctedBudget b k≤243*(4:Int)^(k+b))
    (hgap : 8*correctedBudget b k*h<81*(4:Int)^(k+b)*g) :
    numList (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (count 0 bs) bs ≠
      216*(1+12*value C)*value ds := by
  let A : Int := 4^k
  let e : Nat := 2*k+b
  let j : Nat := 3*k+2*b-2
  let H : Int := 4^e
  let J : Int := 4^j
  let R : Int := 4^b
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  let B := value bs
  let D := value ds
  let E := correctedError c N Q e
  let F := numList c N Q (count 0 bs) bs
  have hA : 0<A := Int.pow_pos (by decide)
  have hH : 0<H := Int.pow_pos (by decide)
  have hJ : 0<J := Int.pow_pos (by decide)
  have hR : 64≤R := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) hb
    dsimp [R]; exact_mod_cast h
  have hscale : H=A*A*R := by
    dsimp [H,A,R,e]
    rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
  have hscale' : H*H=16*A*J := by
    have he : e+e=2+k+j := by dsimp [e,j]; omega
    dsimp [H,A,J]
    rw [←Int.pow_add,he,Int.pow_add,Int.pow_add]
    rfl
  have hscale'' : H=A*4^(k+b) := by
    dsimp [H,A,e]
    rw [show 2*k+b=k+(k+b) by omega,Int.pow_add]
  have hc : 12*A≤c ∧ c≤17*A := by
    dsimp [c]; change A≤value C at hC; change 3*value C≤4*A at hC'; omega
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hN : 0≤N := (count_of_value_lt_power C 0 (k+1) hcv).1
  have hQ : 0≤Q := by
    have h := (firstSum_significant_bound C 0 (k+1) k hcv (by omega)).1
    dsimp [Q]; omega
  have hB0 : H≤B := hB
  have hBhi0 : B<4*H := by change value bs<4^(e+1) at hBhi; rw [Int.pow_succ] at hBhi; dsimp [H]; omega
  have hAA : A≤A*A := by
    have hh := Int.mul_le_mul_of_nonneg_left (show 1≤A by omega) (show 0≤A by omega)
    simpa using hh
  have hR' : 64*A*A≤H := by
    have h := Int.mul_le_mul_of_nonneg_left hR (show 0≤A*A by omega)
    grind +ring
  have hcB : c≤B := by grind +ring
  obtain ⟨hE,hlo,hhi⟩ := numList_corrected_error c N Q e bs (by omega) hN hQ (by omega) hcB hBhi
  change 0≤E at hE
  change correctedMain c B-F≤E*B at hlo
  change F-correctedMain c B≤E*B at hhi
  have hErr : E≤correctedBudget b k*A := by
    have hh := corrected_error_bound C k e hC hC'
    change E≤(3500*(k:Int)+1300*(e:Int)+8800)*A at hh
    have he : (e:Int)=2*(k:Int)+(b:Int) := by dsimp [e]
    unfold correctedBudget
    rw [he] at hh
    grind +ring
  have hr := Int.mul_le_mul_of_nonneg_right hrel (show 0≤A by omega)
  have hEr := Int.mul_le_mul_of_nonneg_left hErr (show (0:Int)≤100 by decide)
  have hrel' : 100*E≤243*H := by rw [hscale'']; grind +ring
  have hg := Int.mul_lt_mul_of_pos_right hgap hA
  have hEg := Int.mul_le_mul_of_nonneg_left hErr (show 0≤8*h by omega)
  have hbudget : 8*E*h<81*H*g := by rw [hscale'']; grind +ring
  have hbpos : 0<lowValue bs := by rw [lowValue_eq_value]; omega
  obtain ⟨xs,hxs⟩ := positive_repr bs hbpos
  rw [lowValue_eq_value] at hxs
  have hbl := leading_bounds xs
  rw [←hxs] at hbl
  have hxlen : xs.length=e := leading_power_unique B xs.length e hbl.1 (by omega) hB0 hBhi0
  rw [hxlen] at hbl
  intro hf
  change F=216*c*D at hf
  rw [hf] at hlo hhi
  obtain ⟨hdlo,hdhi⟩ := corrected_third_bounds A c H J B D E hA hH hJ hc.1 hc.2 hB0 hbl.2
    hscale' hR' hE hrel' hlo hhi
  have hdlo' : (4:Int)^j<3*lowValue ds := by rw [lowValue_eq_value]; exact hdlo
  have hdhi' : lowValue ds<4*(4:Int)^j := by rw [lowValue_eq_value]; exact hdhi
  obtain ⟨ys,hylen,hys⟩ := corrected_leading_unique ds j hdlo' hdhi'
  rw [lowValue_eq_value] at hys
  have hX : H=1*4^xs.length := by rw [hxlen]; simp [H]
  have hY : J=1*4^ys.length := by rw [hylen]; simp [J]
  exact correctedSeparated_sound R T L U A c g h n 1 1 1 xs ys H J B D E
    hR hT hA hH hJ hh hE hL hU hscale hscale' hzl hzu (by decide) (by decide) (by decide)
    (by rw [hxlen]; exact hn) (by rw [hylen]; dsimp [j]; omega) hX hY hxs hys hbl.2 hlo hhi hbudget hcert

/-- Certificate with first-prefix cylinder, exact comparable offset b,
    common gap 4^(-r), and first exponent cutoff. -/
structure CorrectedCert where
  b : Nat
  f : Nat
  p : Int
  depth : Nat
  r : Nat
  cut : Nat
  deriving Repr

def CorrectedCert.valid (z : CorrectedCert) : Bool :=
  decide ((4:Int)^z.f≤z.p ∧ 3*z.p+1≤4*(4:Int)^z.f ∧ 3≤z.b ∧
    z.f≤z.cut ∧ z.depth≤2*z.cut+z.b ∧ z.depth+2≤3*z.cut+2*z.b ∧
    100*correctedBudget z.b z.cut≤243*(4:Int)^(z.cut+z.b) ∧
    8*correctedBudget z.b z.cut*4^z.r<81*(4:Int)^(z.cut+z.b)) &&
  correctedSeparated (4^z.b) (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) z.depth 1 1 1

/-- One accepted concrete certificate excludes the exact third Cantor
    resonance for every compatible first word of length k above its cutoff. -/
theorem correctedCert_no_third (z : CorrectedCert) (C B D : List Bool) (k : Nat)
    (hz : z.valid=true) (hk : z.cut≤k)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hp : value C/4^(k-z.f)=z.p)
    (hB : (4:Int)^(2*k+z.b)≤value B) (hBhi : value B<4^(2*k+z.b+1)) :
    numList (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (count 0 B) B ≠
      216*(1+12*value C)*value D := by
  simp only [CorrectedCert.valid,Bool.and_eq_true,decide_eq_true_eq] at hz
  rcases hz with ⟨⟨hp0,hp1,hb,hf,hn,hj,hr,hg⟩,hcert⟩
  have hT : 0<(4:Int)^z.f := Int.pow_pos (by decide)
  have hh : 0<(4:Int)^z.r := Int.pow_pos (by decide)
  have hc := prefix_interval_of_quotient C k z.f z.p (by omega) hp
  obtain ⟨hrel,hgap⟩ := corrected_budget_propagates z.b z.cut k 1 (4^z.r) hh hk hr (by simpa using hg)
  exact corrected_range_no_third C B D (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) k z.b z.depth
    hT hh (by omega) (by omega) hC hC' hc.1 hc.2 hB hBhi hb (by omega) (by omega) hcert hrel hgap

#print axioms corrected_range_no_third
#print axioms correctedCert_no_third
end BB429.DoubleResonance

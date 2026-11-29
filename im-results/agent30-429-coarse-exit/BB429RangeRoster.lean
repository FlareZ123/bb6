import BB429RangeCutoff

namespace BB429.DoubleResonance
open BB429.PrefixSeparation

private theorem three_value_range (ds : List Bool) : 3*value ds<(4:Int)^ds.length := by
  induction ds with
  | nil => decide
  | cons bit bs ih => cases bit <;> simp [value,Int.pow_succ] <;> omega

/-- Match the leading prefix by integer division rather than by the padded
    representation. The lower word consists of at most k-f Cantor digits. -/
theorem prefix_interval_of_quotient (C : List Bool) (k f : Nat) (p : Int)
    (hf : f≤k) (hp : value C / 4^(k-f)=p) :
    (4:Int)^k*(12*p)≤(1+12*value C)*4^f ∧
    (1+12*value C)*4^f≤(4:Int)^k*(12*p+4) := by
  let R : Int := 4^(k-f)
  let T : Int := 4^f
  have hR : 0<R := Int.pow_pos (by decide)
  have hT : 0<T := Int.pow_pos (by decide)
  have hmod : value C%R=value (C.take (k-f)) := value_take_mod C (k-f)
  have hv : 0≤value (C.take (k-f)) := (value_range _).1
  have hu := three_value_range (C.take (k-f))
  have hpow : (4:Int)^(C.take (k-f)).length≤R := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) (show (C.take (k-f)).length≤k-f by simp; omega)
    dsimp [R]
    exact_mod_cast h
  have he : value C=p*R+value (C.take (k-f)) := by
    change value C/R=p at hp
    have h := Int.emod_def (value C) R
    rw [hp,hmod] at h
    grind +ring
  have h1 : 12*p*R≤1+12*value C := by grind +ring
  have h2 : 1+12*value C≤(12*p+4)*R := by grind +ring
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (show 0≤T by omega)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (show 0≤T by omega)
  have hRT : (4:Int)^k=R*T := by
    dsimp [R,T]
    rw [←Int.pow_add,show k-f+f=k by omega]
  change (4:Int)^k*(12*p)≤(1+12*value C)*T ∧ (1+12*value C)*T≤(4:Int)^k*(12*p+4)
  rw [hRT]
  constructor <;> grind +ring

private theorem succ_le_pow4_roster (k : Nat) : (k:Int)+1≤(4:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ,Int.natCast_succ]; omega

/-- The physical scale equation forces the second word above the uniform
    cutoff when m is at least 4^b times the first leading power. -/
theorem scale_forces_range_cutoff (C B : List Bool) (m : Int) (k b : Nat)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hm : (4:Int)^b*4^k≤m)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    (4:Int)^(2*k+b)≤value B := by
  let A : Int := 4^k
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  let H : Int := 4^b
  have hA : 1≤A := Int.pow_pos (by decide)
  have hH : 1≤H := Int.pow_pos (by decide)
  have hAk : (k:Int)+1≤A := succ_le_pow4_roster k
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; change 3*value C≤4*A at hC'; omega
  have hcount := count_of_value_lt_power C 0 (k+1) hcv
  have hfirst := firstSum_significant_bound C 0 (k+1) k hcv (by omega)
  change 0≤N ∧ N≤2*((k+1:Nat):Int) at hcount
  have hN : 0≤N ∧ N≤2*A := by omega
  have hc : 12*A≤c := by dsimp [c]; change A≤value C at hC; omega
  have hCA : value C≤2*A := by change 3*value C≤4*A at hC'; omega
  have hCA0 : 0≤value C := (value_range C).1
  have hA2 : A≤A*A := by have h:=Int.mul_le_mul_of_nonneg_left hA (by omega : 0≤A); simpa using h
  have hfirst' : firstSum 0 C≤140*(A*A) := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show 60*(k:Int)+70≤70*A by omega) hCA0
    have h2 := Int.mul_le_mul_of_nonneg_left hCA (show 0≤70*A by omega)
    grind +ring
  have hQ : Q≤142*(A*A) := by dsimp [Q]; omega
  change H*A≤m at hm
  have hHA : 0≤H*A := Int.mul_nonneg (by omega) (by omega)
  have hprod := Int.mul_le_mul hc hm hHA (by omega : 0≤c)
  have hc2 := Int.mul_le_mul hc hc (by omega : 0≤12*A) (by omega : 0≤c)
  have hA3 : 0≤A*A*H := Int.mul_nonneg (by omega) (by omega)
  change 27*value B=12*c*m+9*c^2-2*Q at hscale
  have hbound : A*A*H≤value B := by grind +ring
  have hpow : (4:Int)^(2*k+b)=A*A*H := by
    rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
  rw [hpow]
  exact hbound

structure RangeCert where
  f : Nat
  p : Int
  depth : Nat
  r : Nat
  offset : Nat
  deriving Repr

def RangeCert.valid (z : RangeCert) : Bool :=
  decide ((4:Int)^z.f≤z.p ∧ 3*z.p+1≤4*(4:Int)^z.f ∧ z.depth≤z.offset ∧ 2≤z.offset ∧
    100*(22000+1300*(z.offset:Int))≤243*(4:Int)^z.offset ∧
    8*(22000+1300*(z.offset:Int))*((4:Int)^z.f*4^z.r)<81*(4:Int)^z.offset) &&
  rangeSeparated (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) z.depth 1 1 1

/-- A reusable accepted range certificate rules out the third resonance
    for every first-word length matching its prefix, at every scale above
    its uniform ratio threshold. -/
theorem rangeCert_no_third (z : RangeCert) (C B D : List Bool) (k : Nat) (m : Int)
    (hz : z.valid=true)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hf : z.f≤k) (hp : value C/4^(k-z.f)=z.p)
    (hm : (4:Int)^z.offset*4^k≤m)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    numList (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (count 0 B) B ≠ 216*(1+12*value C)*value D := by
  have hc := prefix_interval_of_quotient C k z.f z.p hf hp
  have hb := scale_forces_range_cutoff C B m k z.offset hC hC' hm hscale
  simp only [RangeCert.valid,Bool.and_eq_true,decide_eq_true_eq] at hz
  exact range_uniform_cutoff C B D (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) k z.offset z.depth
    (Int.pow_pos (by decide)) (Int.pow_pos (by decide)) (by decide) hC hC' hc.1 hc.2 hb hz.1.2.2.1 hz.1.2.2.2.1 hz.2 hz.1.2.2.2.2.1 (by simpa using hz.1.2.2.2.2.2)

/-- Disjoint high-prefix cylinders, depth at most ten after the leading one. -/
def rangeRoster : List RangeCert := [
  ⟨1,4,0,0,7⟩,
  ⟨4,321,2,0,10⟩,
  ⟨4,324,2,0,10⟩,
  ⟨5,1281,2,0,11⟩,
  ⟨5,1300,2,0,11⟩,
  ⟨5,1348,4,0,11⟩,
  ⟨5,1364,4,0,11⟩,
  ⟨6,5381,5,0,12⟩,
  ⟨6,5445,5,0,12⟩,
  ⟨7,20817,6,0,13⟩,
  ⟨7,21589,6,0,13⟩,
  ⟨9,333061,6,0,16⟩,
  ⟨10,1310725,9,0,17⟩,
  ⟨10,1310741,9,0,17⟩,
  ⟨10,1310805,9,0,17⟩,
  ⟨10,1311061,9,0,17⟩,
  ⟨10,1332501,9,0,17⟩,
  ⟨10,1381632,8,0,17⟩,
  ⟨10,1392976,9,0,17⟩,
  ⟨10,1393748,9,0,17⟩,
  ⟨10,1398085,9,0,17⟩
]

theorem rangeRoster_valid : rangeRoster.all RangeCert.valid=true := by decide

theorem roster_no_third (z : RangeCert) (hz : z∈rangeRoster) (C B D : List Bool) (k : Nat) (m : Int)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hf : z.f≤k) (hp : value C/4^(k-z.f)=z.p)
    (hm : (4:Int)^z.offset*4^k≤m)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    numList (1+12*value C) (count 0 C) (count 0 C+firstSum 0 C) (count 0 B) B ≠ 216*(1+12*value C)*value D :=
  rangeCert_no_third z C B D k m ((List.all_eq_true.mp rangeRoster_valid) z hz) hC hC' hf hp hm hscale

#print axioms prefix_interval_of_quotient
#print axioms scale_forces_range_cutoff
#print axioms rangeCert_no_third
#print axioms rangeRoster_valid
#print axioms roster_no_third
end BB429.DoubleResonance

import SignedSeparation
import TailCoefficients

namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

private theorem pow2mono {n m : Nat} (h : n≤m) :
    (2:Int)^n≤2^m := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) h

private theorem pow2dvd {n m : Nat} (h : n≤m) :
    (2:Int)^n∣2^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

private theorem ipowmono {a b : Int} (ha : 0≤a) (hab : a≤b) (n : Nat) :
    a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg (by omega)))

private theorem pow_difference_dvd {Y a D : Int} (h : Y=D+a) (t : Nat) :
    D∣Y^t-a^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Int.pow_succ,Int.pow_succ]
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*Y+a^t,?_⟩
    grind

theorem near_power_fold {a D : Int} {n m : Nat}
    (_hn : 0<n) (h : (2:Int)^n=D+a) :
    D∣2^m-2^(m%n)*a^(m/n) := by
  have hdiv := pow_difference_dvd h (m/n)
  obtain ⟨z,hz⟩ := hdiv
  refine ⟨2^(m%n)*z,?_⟩
  have hm := Nat.mod_add_div m n
  have hpow : (2:Int)^m=2^(m%n)*((2:Int)^n)^(m/n) := by
    rw [←Int.pow_mul,←Int.pow_add,hm]
  rw [hpow]
  grind

/-- Uniform width of the reduced numerator and the separating radix.
The extra 3 bits compared with the pure-High calculation cover signed
offsets of arbitrary alternating tails. -/
def longExp (b t : Nat) : Nat := 7+b*(t+1)
def longCut (b t j : Nat) : Nat := b+max (j+12) (longExp b t)+1

/-- Extra radix width for a final Far block of length g. -/
def scaledExp (b t g : Nat) : Nat := 7+2*g+b*(t+1)
def scaledCut (b t j g : Nat) : Nat := b+max (j+12) (scaledExp b t g)+1

theorem scaled_long_split {k r b j g m : Nat} {C a f L : Int}
    (hr : 0<r) (hb : 1≤b) (hbM : b≤24*k+21)
    (hrM : r≤24*k+23) (hC : 0≤C ∧ C≤8*2^(2*g))
    (hL0 : 0<L ∧ L≤42*(k:Int)+44)
    (ha : 0<a ∧ a<2^b)
    (hf : -(3*(b:Int))*a≤f ∧ f≤a)
    (hj : k+1≤2^j)
    (hbig : scaledCut b (m/(b+2*r)) j g+
      scaledExp b (m/(b+2*r)) g+2≤b+2*r)
    (hmod : (2^(b+2*r)-a)∣
      (16+7*C*a)*2^m+42*(r:Int)*a-(L+7*f)) :
    let n := b+2*r
    let t := m/n
    let s := m%n
    let K := (16+7*C*a)*a^t
    let T := L+7*f
    K*2^s+42*(r:Int)*a=T ∨
      ∃ v, 0≤v ∧ v≤K ∧ K*2^s=2^n*v ∧ a*(42*(r:Int)+v)=T := by
  let n := b+2*r
  let t := m/n
  let s := m%n
  let K := (16+7*C*a)*a^t
  let T := L+7*f
  let J : Int := 42*(r:Int)*a
  let E := scaledExp b t g
  let d := scaledCut b t j g
  let B : Int := 2^d
  let D : Int := 2^n-a
  have hn : 0<n := by omega
  have hb2 : b+2≤n := by omega
  have hs : s<n := Nat.mod_lt m hn
  have hY : (2:Int)^n=D+a := by omega
  have hDhalf : (2:Int)^(n-1)<D := by
    have h1 := pow2mono (show b≤n-2 by omega)
    have h2 : (2:Int)^n=2^(n-2)*4 := by
      rw [show n=n-2+2 by omega,Int.pow_add]; rfl
    have h3 : (2:Int)^(n-1)=2^(n-2)*2 := by
      rw [show n-1=n-2+1 by omega,Int.pow_add]; rfl
    have hp : 0<(2:Int)^(n-2) := Int.pow_pos (by decide)
    omega
  have hD : 0<D := by
    have hp : 0<(2:Int)^(n-1) := Int.pow_pos (by decide)
    omega
  have hX : (2:Int)^s≤D := by
    have hp := pow2mono (show s≤n-1 by omega)
    omega
  have hK0 : 0<K := by
    have h1 := Int.mul_nonneg hC.1 (by omega : 0≤a)
    have h2 : 0<(16+7*C*a) := by
      rw [Int.mul_assoc]
      omega
    exact Int.mul_pos h2 (Int.pow_pos ha.1)
  have hK : K<2^E := by
    have h1 := Int.mul_le_mul_of_nonneg_right hC.2 (by omega : 0≤a)
    have hp : 0<(2:Int)^b := Int.pow_pos (by decide)
    have hG : 1≤(2:Int)^(2*g) := by
      have := Int.pow_pos (n:=2) (m:=2*g) (by decide)
      omega
    have hG' := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤2^b by omega) (by omega : 0≤(2:Int)^(2*g))
    have h2 : 16+7*C*a<128*2^(2*g)*2^b := by
      have h3 := Int.mul_le_mul_of_nonneg_left (show a≤2^b by omega) (show 0≤8*(2:Int)^(2*g) by omega)
      have h4 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:Int)≤7)
      rw [show 7*(C*a)=7*C*a by ac_rfl] at h4
      grind
    have h3 := ipowmono (by omega : 0≤a) (by omega : a≤2^b) t
    have h4 := Int.mul_lt_mul h2 h3 (Int.pow_pos ha.1)
      (by have := Int.pow_pos (n:=2) (m:=b) (by decide)
          exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide) (by omega : 0<(2:Int)^(2*g))) this))
    change K<128*2^(2*g)*2^b*(2^b)^t at h4
    rw [←Int.pow_mul,show (128:Int)=2^7 by decide,←Int.pow_add,←Int.pow_add,←Int.pow_add] at h4
    have he : 7+2*g+b+b*t=E := by unfold E scaledExp; rw [Nat.mul_add,Nat.mul_one]; omega
    rwa [he] at h4
  -- All terms not involving K fit below the smaller radix.
  have hj' : (k:Int)+1≤2^j := by exact_mod_cast hj
  have hbr : (b:Int)≤24*((k:Int)+1) ∧ (r:Int)≤24*((k:Int)+1) := by omega
  have hL : L≤44*((k:Int)+1) := by omega
  have hJ0 : 0≤J := by
    exact Int.mul_nonneg (by omega) (by omega)
  have hf' : -(21*(b:Int))*a≤7*f ∧ 7*f≤21*(b:Int)*a := by
    have h2 := Int.mul_le_mul_of_nonneg_right (show 7≤21*(b:Int) by omega) (by omega : 0≤a)
    grind
  have hbound0 : J+T<2^(b+j+12) ∧ J-T<2^(b+j+12) := by
    have hh := Int.mul_le_mul_of_nonneg_right
      (show 42*(r:Int)+21*(b:Int)≤1512*((k:Int)+1) by omega)
      (by omega : 0≤a)
    have hk : 0<(k:Int)+1 := by omega
    have hh2 := Int.mul_lt_mul_of_pos_left ha.2 hk
    have hh3 := Int.mul_le_mul_of_nonneg_right hj' (Int.pow_nonneg (m:=b) (by decide : 0≤(2:Int)))
    have hh4 := pow2mono (show 0≤b by omega)
    simp at hh4
    have hh5 : ((k:Int)+1)*a<2^j*2^b := Int.lt_of_lt_of_le hh2 hh3
    have hh6 : ((k:Int)+1)≤((k:Int)+1)*a := by
      have := Int.mul_le_mul_of_nonneg_left (show 1≤a by omega) (by omega : 0≤(k:Int)+1)
      simpa using this
    have he : (2:Int)^(b+j+12)=4096*(2^j*2^b) := by
      rw [Int.pow_add,Int.pow_add,show (2:Int)^12=4096 by decide]
      ac_rfl
    rw [Int.add_mul,Int.mul_assoc] at hh
    rw [Int.neg_mul] at hf'
    change -(21*(b:Int)*a)≤7*f ∧ 7*f≤21*(b:Int)*a at hf'
    dsimp [J,T]
    rw [he]
    grind
  have hAK : a*K<2^(b+E) := by
    rw [Int.pow_add]
    exact Int.mul_lt_mul ha.2 (by omega : K≤2^E) hK0 (Int.pow_nonneg (by decide))
  have hd1 : b+j+12≤d-1 := by
    dsimp [d,scaledCut]
    have := Nat.le_max_left (j+12) E
    omega
  have hd2 : b+E≤d-1 := by
    dsimp [d,scaledCut]
    have := Nat.le_max_right (j+12) E
    omega
  have hB : 0<B := Int.pow_pos (by decide)
  have hlow : -B<J-T := by
    have h1 := Int.lt_of_lt_of_le hbound0.1 (pow2mono hd1)
    have h2 : (2:Int)^(d-1)≤B := pow2mono (by omega)
    have h3 := Int.mul_nonneg (by omega : 0≤a) (by omega : 0≤K)
    omega
  have hhigh : J+a*K-T<B := by
    have h1 := Int.lt_of_lt_of_le hbound0.2 (pow2mono hd1)
    have h2 := Int.lt_of_lt_of_le hAK (pow2mono hd2)
    have he : B=2^(d-1)*2 := by
      unfold B
      rw [show d=d-1+1 by omega,Int.pow_add]
      rfl
    omega
  have hbig' : d+E+2≤n := hbig
  have hBD : B≤D := by
    have := pow2mono (show d≤n-1 by omega)
    omega
  have hsmall : K*B+J+T<D ∧ K*B+J-T<D := by
    have h1 := Int.mul_lt_mul_of_pos_right hK hB
    change K*B<2^E*2^d at h1
    rw [←Int.pow_add] at h1
    have h2 := pow2mono (show d-1≤E+d by omega)
    have h3 := pow2mono (show E+d+1≤n-1 by omega)
    rw [Int.pow_succ] at h3
    have h4 := Int.lt_of_lt_of_le hbound0.1 (pow2mono hd1)
    have h5 := Int.lt_of_lt_of_le hbound0.2 (pow2mono hd1)
    omega
  have hBY : B∣(2:Int)^n := pow2dvd (by omega)
  have hcase : (2:Int)^s≤B ∨ B∣(2:Int)^s := by
    rcases Nat.le_total s d with h|h
    · exact Or.inl (pow2mono h)
    · exact Or.inr (pow2dvd h)
  have hfold := near_power_fold (m:=m) hn hY
  have hmod' : D∣K*2^s+J-T := by
    obtain ⟨z,hz⟩ := hmod
    obtain ⟨w,hw⟩ := hfold
    change (16+7*C*a)*2^m+J-T=D*z at hz
    change (2:Int)^m-2^s*a^t=D*w at hw
    refine ⟨z-(16+7*C*a)*w,?_⟩
    dsimp [K]
    grind
  have hres := signed_separation hY (by omega) hD hB hK0 (Int.pow_pos (by decide))
    hX hJ0 hsmall.1 hsmall.2 hlow hhigh hBD hBY hcase hmod'
  rcases hres with h|⟨v,hv0,hvK,h1,h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,hv0,hvK,h1,by
      change J+a*v=T at h2
      dsimp [J] at h2
      rw [Int.mul_add,show a*(42*(r:Int))=42*(r:Int)*a by ac_rfl]
      exact h2⟩


theorem long_split {k r b j : Nat} {C a f : Int}
    (hr : 0<r) (hb : 1≤b) (hbM : b≤24*k+21)
    (hrM : r≤24*k+23) (hC : 0≤C ∧ C≤8)
    (ha : 0<a ∧ a<2^b)
    (hf : -(3*(b:Int))*a≤f ∧ f≤a)
    (hj : k+1≤2^j)
    (hbig : longCut b ((24*k+21)/(b+2*r)) j+
      longExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : (2^(b+2*r)-a)∣
      (16+7*C*a)*2^(24*k+21)+42*(r:Int)*a-(42*(k:Int)+44+7*f)) :
    let n := b+2*r
    let m := 24*k+21
    let t := m/n
    let s := m%n
    let K := (16+7*C*a)*a^t
    let T := 42*(k:Int)+44+7*f
    K*2^s+42*(r:Int)*a=T ∨
      ∃ v, 0≤v ∧ v≤K ∧ K*2^s=2^n*v ∧ a*(42*(r:Int)+v)=T := by
  apply scaled_long_split (g:=0) (m:=24*k+21) hr hb hbM hrM (by simpa using hC)
    (by omega : 0<42*(k:Int)+44 ∧ 42*(k:Int)+44≤42*(k:Int)+44) ha hf hj
  · simpa [scaledCut,scaledExp,longCut,longExp] using hbig
  · exact hmod

#print axioms near_power_fold
#print axioms long_split
#print axioms scaled_long_split
end BB6.Agent2F321LongTail

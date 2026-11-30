import DepthFreePrecision

namespace BB6.Agent10.DepthFreePrecision

def seam (k : Nat) : Nat := 2*k+5

structure Rep (k x : Nat) where
  a : Nat
  C : Nat
  b : Int
  ha : a ≤ k+3
  hpos : 0<C
  hodd : C%2=1
  hC3 : 3∣C
  hb3 : (3:Int)∣b
  hx : (x:Int)=(2:Int)^a*(C:Int)+b

def Rep.A {k x : Nat} (R : Rep k x) : Nat := 2^R.a
def Rep.B {k x : Nat} (R : Rep k x) : Nat := R.b.natAbs+seam k

theorem Rep.B_pos {k x : Nat} (R : Rep k x) : 0<R.B := by
  simp [Rep.B,seam]; omega

def weight (k' t : Nat) : Nat := 3^(t+1)*(2*seam k'+1)

/-- Exact arithmetic of a successful odd level exit, including the
unbounded preceding same-level block. -/
structure OddExit (k x k' y w t d D : Nat) : Prop where
  hk : k<k'
  hw : 0<w
  hd : d%2=1
  hD : D%2=1
  hDlo : seam k+2≤D
  hdef : x+2^w*D=2^(k+4)+seam k
  hparam : 2*2^t*d+D=2^(k+4)+seam k
  hy : y=3^(t+1)*d

private theorem pow_div {a n : Nat} (h : a≤n) : (2:Int)^a∣(2:Int)^n := by
  rw [show n=a+(n-a) by omega,Int.pow_add]
  exact Int.dvd_mul_right _ _

private theorem odd_pow_unique (a h C d : Nat)
    (hC : C%2=1) (hd : d%2=1)
    (heq : 2^a*C=2^h*d) : a=h := by
  have no_large (a h C d : Nat) (hC : C%2=1)
      (heq : 2^a*C=2^h*d) : h≤a := by
    by_cases hle : h≤a
    · exact hle
    · have hp : 2^h=2^a*(2^(h-a)) := by rw [←Nat.pow_add,show a+(h-a)=h by omega]
      rw [hp, Nat.mul_assoc] at heq
      have hh := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq
      have hp2 : 2^(h-a)=2^(h-a-1)*2 := by rw [←Nat.pow_succ,show (h-a-1).succ=h-a by omega]
      rw [hp2] at hh
      have hdiv : 2 ∣ C := ⟨2^(h-a-1)*d, by rw [hh]; ac_rfl⟩
      have hm := Nat.mod_eq_zero_of_dvd hdiv
      omega
  exact Nat.le_antisymm (no_large h a d C hd heq.symm) (no_large a h C d hC heq)

private theorem pow3_odd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem pow3_dvd (n : Nat) : 3∣3^(n+1) := by
  refine ⟨3^n,?_⟩
  rw [Nat.pow_succ,Nat.mul_comm]

private theorem pow3_dvd_int (n : Nat) : (3:Int)∣(3:Int)^(n+1) := by
  have h := pow3_dvd n
  exact_mod_cast h

private theorem pow2_even_of_pos (n : Nat) (hn : 0<n) : 2^n%2=0 := by
  rw [show n=n-1+1 by omega,Nat.pow_succ]
  omega

private theorem int_small_div {a h : Nat} {C T : Int}
    (hT : T ≠ 0) (hs : T.natAbs < 2^a)
    (hd : (2:Int)^h∣(2:Int)^a*C+T) : h<a ∧ (2:Int)^h∣T := by
  by_cases hle : a≤h
  · have h1 := Int.dvd_trans (pow_div hle) hd
    have h2 := Int.dvd_sub h1 (Int.dvd_mul_right ((2:Int)^a) C)
    have h3 : (2:Int)^a∣T := by
      have he : (2:Int)^a*C+T-(2:Int)^a*C=T := by omega
      rwa [he] at h2
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by simpa [Int.natAbs_pow] using hs)
    contradiction
  · have hh : h<a := by omega
    have h1 : (2:Int)^h∣(2:Int)^a*C :=
      Int.dvd_mul_of_dvd_left (pow_div (by omega))
    have h2 := Int.dvd_sub hd h1
    have he : (2:Int)^a*C+T-(2:Int)^a*C=T := by omega
    rw [he] at h2
    exact ⟨hh,h2⟩

private theorem pow_cast (n : Nat) : (↑(2^n : Nat):Int) = (2:Int)^n := by simp
private theorem pow3_cast (n : Nat) : (↑(3^n : Nat):Int) = (3:Int)^n := by simp


/-- The exact signed representation either persists at depth-free cost
or the outgoing valuation alone exhausts its remaining precision. -/
theorem step_preserve {k x k' y w t d D : Nat}
    (R : Rep k x) (E : OddExit k x k' y w t d D)
    (guarded : R.B*(seam k+1)<R.A) :
    R.A ≤ R.B*3^(t+1) ∨
      ∃ R' : Rep k' y, R.A*R'.B ≤ R'.A*(R.B*weight k' t) := by
  let a := R.a
  let C := R.C
  let b := R.b
  let v := seam k
  let v' := seam k'
  let A := (2:Int)^a
  let M := 2^(k+4-a)
  let W := (2:Int)^w
  let H := (2^w-1)*M+C
  let T := (W-1)*(v:Int)+b
  have ha : a≤k+3 := R.ha
  have hC : 0<C := R.hpos
  have hCodd : C%2=1 := R.hodd
  have hx : (x:Int)=A*(C:Int)+b := R.hx
  have hM : M%2=0 := pow2_even_of_pos _ (by omega)
  have hHodd : H%2=1 := by
    dsimp [H]
    rw [Nat.add_mod,Nat.mul_mod,hM,hCodd]
    simp
  have hHpos : 0<H := by dsimp [H]; omega
  have hAM : A*(M:Int)=(2:Int)^(k+4) := by
    dsimp [A,M]
    rw [←Int.pow_add,show a+(k+4-a)=k+4 by omega]
  have hWpos : 0<W := by
    dsimp [W]
    exact Int.pow_pos (by decide : 0<(2:Int))
  have hWnat : 1≤2^w := Nat.one_le_pow _ _ (by decide)
  have hDlo : v+2≤D := E.hDlo
  have hdef : W*(D:Int)=A*((M:Int)-(C:Int))+(v:Int)-b := by
    have he : (x:Int)+(2:Int)^w*(D:Int)=(2:Int)^(k+4)+(v:Int) := by
      exact_mod_cast E.hdef
    rw [hx,←hAM] at he
    change A*(C:Int)+b+W*(D:Int)=A*(M:Int)+(v:Int) at he
    rw [Int.mul_sub]
    omega
  have hparam : 2*(2:Int)^t*(d:Int)+(D:Int)=A*(M:Int)+(v:Int) := by
    rw [hAM]
    exact_mod_cast E.hparam
  have hscaled : (2:Int)^(w+t+1)*(d:Int)=A*(H:Int)+T := by
    have hp : (2:Int)^(w+t+1)=W*(2*(2:Int)^t) := by
      dsimp [W]
      rw [show w+t+1=w+t+1 by rfl,Int.pow_add,Int.pow_add]
      simp only [Int.pow_one]
      ac_rfl
    have hH : (H:Int)=(W-1)*(M:Int)+(C:Int) := by
      dsimp [H,W]
      rw [Int.natCast_sub hWnat]
      simp
    rw [hp,hH]
    dsimp [T]
    calc
      W*(2*(2:Int)^t)*(d:Int)=W*(2*(2:Int)^t*(d:Int)) := by ac_rfl
      _ = W*(A*(M:Int)+(v:Int)-(D:Int)) := by
        congr 1
        omega
      _ = W*(A*(M:Int))+W*(v:Int)-W*(D:Int) := by
        rw [Int.mul_sub,Int.mul_add]
      _ = _ := by rw [hdef]; grind
  have hvgrow : v≤v' := by
    have hk := E.hk
    dsimp [v,v',seam]
    omega
  have hB : R.B < 2^a := by
    have hmul : R.B≤R.B*(v+1) := by
      simpa using Nat.mul_le_mul_left R.B (show 1≤v+1 by omega)
    exact Nat.lt_of_le_of_lt hmul guarded
  by_cases hres : b=(v:Int)
  · -- primary resonance
    right
    have hDpos : 0<D := by omega
    have hMgt : C<M := by
      rw [hres] at hdef
      have hApos : 0<A := Int.pow_pos (by decide : 0<(2:Int))
      have hWDpos : 0<W*(D:Int) := Int.mul_pos hWpos (by omega)
      have hpos : 0<A*((M:Int)-(C:Int)) := by omega
      have hMC : 0<(M:Int)-(C:Int) := by
        by_cases hh : 0<(M:Int)-(C:Int)
        · exact hh
        · have hnon : (M:Int)-(C:Int)≤0 := by omega
          have hn := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤A) hnon
          omega
      omega
    let D0 := M-C
    have hD0odd : D0%2=1 := by dsimp [D0]; omega
    have hD0cast : (D0:Int)=(M:Int)-(C:Int) := by
      dsimp [D0]
      exact Int.natCast_sub (by omega)
    have hDeq : 2^w*D=2^a*D0 := by
      rw [hres,←hD0cast] at hdef
      have hh : (2:Int)^w*(D:Int)=(2:Int)^a*(D0:Int) := by
        change W*(D:Int)=A*(D0:Int)
        omega
      exact_mod_cast hh
    have hwa := odd_pow_unique w a D D0 E.hD hD0odd hDeq
    have hD0 : D=D0 := by
      rw [hwa] at hDeq
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hDeq
    let q := (D-v)/2
    have hqpos : 0<q := by dsimp [q]; omega
    have hvodd : v%2=1 := by dsimp [v,seam]; omega
    have hqD : 2*q+v=D := by
      have hd := E.hD
      dsimp [q]
      omega
    have hq2 : 2*q<M := by
      rw [hD0] at hqD
      dsimp [D0] at hqD
      omega
    have hM2 : M=2*2^(k+3-a) := by
      dsimp [M]
      rw [show k+4-a=k+3-a+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have hqsmall : q<2^(k+3-a) := by rw [hM2] at hq2; omega
    have hqK : q<2^(k+3) := by
      exact Nat.lt_of_lt_of_le hqsmall ((Nat.pow_le_pow_iff_right (by decide)).mpr (by omega))
    have hP : 2^t*d+q=2^(k+3) := by
      have hp := E.hparam
      rw [←hqD,show 2^(k+4)=2*2^(k+3) by rw [Nat.pow_succ,Nat.mul_comm]] at hp
      change 2*2^t*d+(2*q+v)=2*2^(k+3)+v at hp
      rw [Nat.mul_assoc] at hp
      omega
    have ht : t<k+3 := by
      by_cases ht : t<k+3
      · exact ht
      · exfalso
        have hdiv : 2^(k+3)∣2^t*d :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
        have hqdiv : 2^(k+3)∣q := (Nat.dvd_add_iff_right hdiv).mpr ?_
        · have hle := Nat.le_of_dvd hqpos hqdiv
          omega
        · rw [hP]
          exact Nat.dvd_refl _
    have hqt : 2^t∣q := by
      have hd1 : 2^t∣2^t*d := Nat.dvd_mul_right _ _
      apply (Nat.dvd_add_iff_right hd1).mpr
      rw [hP]
      exact Nat.pow_dvd_pow 2 (by omega)
    have heq : 2^t≤q := Nat.le_of_dvd hqpos hqt
    obtain ⟨u,hu⟩ := hqt
    let a' := k+3-t
    let C' := 3^(t+1)
    let b' := -((3:Int)^(t+1)*(u:Int))
    have hpow : 2^(k+3)=2^t*2^a' := by
      rw [←Nat.pow_add,show t+a'=k+3 by dsimp [a']; omega]
    have hdu : d+u=2^a' := by
      rw [hu,hpow,←Nat.mul_add] at hP
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hP
    have hC'odd : C'%2=1 := pow3_odd _
    have hC'pos : 0<C' := Nat.pow_pos (by decide)
    have hC'3 : 3∣C' := pow3_dvd _
    have hb'3 : (3:Int)∣b' := Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_left (pow3_dvd_int t))
    have hy' : (y:Int)=(2:Int)^a'*(C':Int)+b' := by
      have hy : (y:Int)=(3:Int)^(t+1)*(d:Int) := by exact_mod_cast E.hy
      have he : (d:Int)=(2:Int)^a'-(u:Int) := by
        have hh : (d:Int)+(u:Int)=(2:Int)^a' := by exact_mod_cast hdu
        omega
      rw [hy,he,Int.mul_sub]
      dsimp [C',b']
      grind
    have ha' : a'≤k'+3 := by
      have hk := E.hk
      dsimp [a']
      omega
    let R' : Rep k' y := ⟨a',C',b',ha',hC'pos,hC'odd,hC'3,hb'3,hy'⟩
    refine ⟨R',?_⟩
    have hAq : 2^a*q≤2^t*2^a' := by
      rw [←hpow]
      calc
        2^a*q≤2^a*2^(k+3-a) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [←Nat.pow_add,show a+(k+3-a)=k+3 by omega]
    have hb'Eq : 2^t*b'.natAbs=3^(t+1)*q := by
      dsimp [b']
      simp [Int.natAbs_mul,Int.natAbs_pow,hu]
      ac_rfl
    have hp := primary_budget (2^a) (2^a') (2^t) q (3^(t+1)) b'.natAbs v'
      (Nat.pow_pos (by decide)) hAq heq hb'Eq
    change R.A*R'.B≤R'.A*(3^(t+1)+v') at hp
    have h1 : 1≤3^(t+1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1≤R.B := R.B_pos
    have hmul : v'≤3^(t+1)*v' := by
      simpa using Nat.mul_le_mul_right v' h1
    have hsum : 3^(t+1)+v'≤3^(t+1)*(2*v'+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have hh : 3^(t+1)*v'≤3^(t+1)*(2*v') := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsum2 : 3^(t+1)+v'≤R.B*weight k' t := by
      change 3^(t+1)+v'≤R.B*(3^(t+1)*(2*v'+1))
      exact Nat.le_trans hsum (by simpa using Nat.mul_le_mul_right (3^(t+1)*(2*v'+1)) h2)
    exact Nat.le_trans hp (Nat.mul_le_mul_left _ hsum2)

  · -- ordinary or secondary
    have hne : (v:Int)-b≠0 := by omega
    have hbv : ((v:Int)-b).natAbs≤R.B := by
      have hh := Int.natAbs_sub_le (v:Int) b
      simpa [Rep.B,v,Nat.add_comm] using hh
    have hdiv : (2:Int)^w∣A*((M:Int)-(C:Int))+(v:Int)-b := ⟨D,hdef.symm⟩
    have hdiv' : (2:Int)^w∣(2:Int)^a*((M:Int)-(C:Int))+((v:Int)-b) := by
      have he : A*((M:Int)-(C:Int))+(v:Int)-b=(2:Int)^a*((M:Int)-(C:Int))+((v:Int)-b) := by
        dsimp [A]
        omega
      rwa [he] at hdiv
    obtain ⟨hwa,hsmall⟩ := int_small_div hne (Nat.lt_of_le_of_lt hbv hB) hdiv'
    have hwle : 2^w≤R.B := by
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hsmall)
      exact Nat.le_trans (by simpa [Int.natAbs_pow] using hh) hbv
    have hTbound : T.natAbs≤R.B*(v+1) := by
      have hT0 : T.natAbs≤(W-1).natAbs*v+b.natAbs := by
        dsimp [T]
        simpa [Int.natAbs_mul] using Int.natAbs_add_le ((W-1)*(v:Int)) b
      have hWabs : (W-1).natAbs≤2^w := by
        have hWcast : W=(↑(2^w:Nat):Int) := by simp [W]
        rw [hWcast]
        change ((↑(2^w:Nat):Int)-(↑(1:Nat):Int)).natAbs≤2^w
        rw [←Int.natCast_sub hWnat]
        simp
      have hm := Nat.mul_le_mul_right v (Nat.le_trans hWabs hwle)
      rw [Nat.mul_add,Nat.mul_one]
      have hBdef : R.B=b.natAbs+v := rfl
      rw [hBdef] at hm ⊢
      omega
    by_cases hzero : T=0
    · -- secondary cancellation
      left
      rw [hzero,Int.add_zero] at hscaled
      have heq : 2^a*H=2^(w+t+1)*d := by
        have h' := hscaled.symm
        change (2:Int)^a*(H:Int)=(2:Int)^(w+t+1)*(d:Int) at h'
        exact_mod_cast h' 
      have he := odd_pow_unique a (w+t+1) H d hHodd E.hd heq
      exact secondary_budget a w t R.B he hwle
    · -- ordinary
      right
      let h := w+t+1
      have hdiv : (2:Int)^h∣(2:Int)^a*(H:Int)+T := ⟨d,hscaled.symm⟩
      obtain ⟨hh, hc⟩ := int_small_div hzero (Nat.lt_of_le_of_lt hTbound guarded) hdiv
      obtain ⟨c,hc⟩ := hc
      let a' := a-h
      let C' := 3^(t+1)*H
      let b' := (3:Int)^(t+1)*c
      have hA : (2:Int)^a=(2:Int)^h*(2:Int)^a' := by
        rw [←Int.pow_add]
        congr 1
        dsimp [a']
        omega
      have hd' : (d:Int)=(2:Int)^a'*(H:Int)+c := by
        change (2:Int)^h*(d:Int)=(2:Int)^a*(H:Int)+T at hscaled
        rw [hA,hc,Int.mul_assoc,←Int.mul_add] at hscaled
        exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide)) hscaled
      have hC'odd : C'%2=1 := by
        dsimp [C']
        rw [Nat.mul_mod,pow3_odd,hHodd]
      have hC'pos : 0<C' := Nat.mul_pos (Nat.pow_pos (by decide)) hHpos
      have hC'3 : 3∣C' := Nat.dvd_trans (pow3_dvd t) (Nat.dvd_mul_right _ _)
      have hb'3 : (3:Int)∣b' := Int.dvd_mul_of_dvd_left (pow3_dvd_int t)
      have hy' : (y:Int)=(2:Int)^a'*(C':Int)+b' := by
        have hy : (y:Int)=(3:Int)^(t+1)*(d:Int) := by exact_mod_cast E.hy
        rw [hy,hd',Int.mul_add]
        dsimp [C',b']
        congr 1
        ac_rfl
      have ha' : a'≤k'+3 := by
        have hk := E.hk
        dsimp [a']
        omega
      let R' : Rep k' y := ⟨a',C',b',ha',hC'pos,hC'odd,hC'3,hb'3,hy'⟩
      refine ⟨R',?_⟩
      have hbEq : 2^h*b'.natAbs=3^(t+1)*T.natAbs := by
        have hcn := congrArg Int.natAbs hc
        rw [Int.natAbs_mul,Int.natAbs_pow] at hcn
        simp at hcn
        dsimp [b']
        rw [Int.natAbs_mul,Int.natAbs_pow]
        simp
        rw [hcn]
        ac_rfl
      have hOrd := ordinary_budget w t R.B v v' T.natAbs b'.natAbs hwle hvgrow hTbound hbEq
      change 2^h*R'.B≤R.B*weight k' t at hOrd
      have hAeq : R.A=2^h*R'.A := by
        change 2^a=2^h*2^a'
        rw [←Nat.pow_add,show h+a'=a by dsimp [a']; omega]
      rw [hAeq]
      calc
        (2^h*R'.A)*R'.B=R'.A*(2^h*R'.B) := by ac_rfl
        _ ≤ R'.A*(R.B*weight k' t) := Nat.mul_le_mul_left _ hOrd



/-- Product-indexed sequences of exact odd level exits. -/
inductive Chain (k0 x0 : Nat) : Nat → Nat → Nat → Prop
  | nil : Chain k0 x0 k0 x0 1
  | snoc {k x k' y w t d D F : Nat} :
      Chain k0 x0 k x F → OddExit k x k' y w t d D →
      Chain k0 x0 k' y (F*weight k' t)

theorem weight_pos (k t : Nat) : 0<weight k t := by
  unfold weight
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem chain_weight_pos {k0 x0 k x F : Nat} (P : Chain k0 x0 k x F) : 0<F := by
  induction P with
  | nil => decide
  | snoc _ E ih => exact Nat.mul_pos ih (weight_pos _ _)

/-- Arbitrarily many odd exits preserve the precision ratio provided
their valuation-only product remains inside the initial budget. -/
theorem chain_represent {k0 x0 k x F : Nat}
    (P : Chain k0 x0 k x F) (R0 : Rep k0 x0)
    (budget : (R0.B*F)*(seam k+1)<R0.A) :
    ∃ R : Rep k x, R0.A*R.B≤R.A*(R0.B*F) := by
  induction P with
  | nil =>
      exact ⟨R0, by simp⟩
  | @snoc k x k' y w t d D F P E ih =>
      have hwp : 1≤weight k' t := weight_pos _ _
      have hF : F≤F*weight k' t := by
        simpa using Nat.mul_le_mul_left F hwp
      have hseam : seam k+1≤seam k'+1 := by
        have hk := E.hk
        simp [seam]; omega
      have hbudget : (R0.B*F)*(seam k+1)<R0.A := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left R0.B hF) hseam
        exact Nat.lt_of_le_of_lt hmul budget
      obtain ⟨R,hprop⟩ := ih hbudget
      have hg := guard R0.A R.A R0.B R.B F (seam k+1) R.B_pos hprop hbudget
      rcases step_preserve R E hg with hexh | ⟨R',hstep⟩
      · exfalso
        have hbad : R0.A*R.B≤((R0.B*F)*3^(t+1))*R.B := by
          calc
            R0.A*R.B≤R.A*(R0.B*F) := hprop
            _≤(R.B*3^(t+1))*(R0.B*F) := Nat.mul_le_mul_right _ hexh
            _ = _ := by ac_rfl
        have hb := Nat.le_of_mul_le_mul_right hbad R.B_pos
        have h1 : 3^(t+1)≤weight k' t := by
          unfold weight
          simpa using Nat.mul_le_mul_left (3^(t+1)) (show 1≤2*seam k'+1 by omega)
        have h2 : (R0.B*F)*3^(t+1)≤(R0.B*(F*weight k' t))*(seam k'+1) := by
          calc
            (R0.B*F)*3^(t+1)≤(R0.B*F)*weight k' t := Nat.mul_le_mul_left _ h1
            _ = R0.B*(F*weight k' t) := by ac_rfl
            _ ≤ _ := by
              simpa using Nat.mul_le_mul_left (R0.B*(F*weight k' t)) (show 1≤seam k'+1 by omega)
        omega
      · exact ⟨R',compose R0.A R.A R'.A R0.B R.B R'.B F (weight k' t) R.B_pos hprop hstep⟩

#print axioms step_preserve
#print axioms chain_represent

end BB6.Agent10.DepthFreePrecision

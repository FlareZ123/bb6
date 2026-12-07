import LongCandidateBounds
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

private theorem two_dvd' {n m : Nat} (h : n≤m) :
    (2:Int)^n∣2^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

private theorem two_mod8 {n : Nat} (hn : 3≤n) :
    (2:Int)^n%8=0 :=
  Int.emod_eq_zero_of_dvd (two_dvd' hn : (8:Int)∣2^n)

private theorem odd_pow' {a : Int} (ha : a%2=1) (t : Nat) :
    a^t%2=1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ,Int.mul_emod,ih,ha]; decide

private theorem odd_cancel8 {a B : Int} (ha : a%2=1) (h : (a*B)%8=0) :
    B%8=0 := by
  rw [Int.mul_emod] at h
  have ha8 : a%8=1∨a%8=3∨a%8=5∨a%8=7 := by omega
  rcases ha8 with h1|h1|h1|h1 <;> rw [h1] at h <;> omega

/-- An authentic small-anchor signature forbids a split whose remainder
vanishes modulo eight.  The exact root balance, not the relaxed congruence,
is essential here. -/
theorem root_remainder_nonzero {m n r : Nat} {C a f L B : Int}
    (hm : 3≤m) (hn : 3≤n) (ha : a%2=1) (hB : B%8≠0)
    (he : 7*(2^n-a)*B=(16+7*2^n*C)*2^m+42*(r:Int)*a-(L+7*f)) :
    ¬(8:Int)∣L+7*f-42*(r:Int)*a := by
  intro hd
  obtain ⟨x,hx⟩ := (two_dvd' hn : (8:Int)∣2^n)
  obtain ⟨y,hy⟩ := (two_dvd' hm : (8:Int)∣2^m)
  obtain ⟨w,hw⟩ := hd
  have hh : (8:Int)∣7*a*B := by
    refine ⟨7*x*B-(16+7*2^n*C)*y+w,?_⟩
    grind
  have ho : (7*a)%2=1 := by omega
  exact hB (odd_cancel8 ho (Int.emod_eq_zero_of_dvd hh))

theorem tail_final_parity {w : List Letter} :
    (coeffs (w++[.high])).offset%2=(coeffs (w++[.high])).cost%2 := by
  rw [coeffs_snoc]
  simp [advance]
  omega

/-- The two viable leading scales admit only the extremal remainder
s=1 or n-s=1; all other split candidates violate the small-root signature. -/
theorem root_extremal_split {k r b : Nat} {C a f B : Int}
    (hC : C=5∨C=8) (hb : b%2=0) (hn : 3≤b+2*r)
    (ha : a%2=1) (hf : f%2=0) (hB : B%8≠0)
    (he : 7*(2^(b+2*r)-a)*B=
      (16+7*2^(b+2*r)*C)*2^(24*k+21)+42*(r:Int)*a-(42*(k:Int)+44+7*f))
    (hsplit :
      let n := b+2*r
      let m := 24*k+21
      let t := m/n
      let s := m%n
      let K := (16+7*C*a)*a^t
      let T := 42*(k:Int)+44+7*f
      (1≤t ∧ K*2^s+42*(r:Int)*a=T) ∨
      ∃ delta x, 1≤delta ∧ delta≤3 ∧ delta=n-s ∧ 0<x ∧
        K=2^delta*x ∧ a*(42*(r:Int)+x)=T) :
    let n := b+2*r
    let m := 24*k+21
    let t := m/n
    let s := m%n
    let T := 42*(k:Int)+44+7*f
    (C=5 ∧ s=1 ∧ 1≤t ∧
       2*(16+35*a)*a^t+42*(r:Int)*a=T) ∨
    (C=8 ∧ s+1=n ∧
       4*(2+7*a)*a^(t+1)+42*(r:Int)*a=T) := by
  let n := b+2*r
  let m := 24*k+21
  let t := m/n
  let s := m%n
  let T := 42*(k:Int)+44+7*f
  let K := (16+7*C*a)*a^t
  have hne : 0<n := by dsimp [n]; omega
  have hs : s<n := Nat.mod_lt m hne
  have hm : n*t+s=m := Nat.div_add_mod m n
  have hn2 : n%2=0 := by dsimp [n]; omega
  have hnt : (n*t)%2=0 := by rw [Nat.mul_mod,hn2]; simp
  have hso : s%2=1 := by dsimp [m] at hm; omega
  change (C=5 ∧ s=1 ∧ 1≤t ∧ 2*(16+35*a)*a^t+42*(r:Int)*a=T) ∨
    (C=8 ∧ s+1=n ∧ 4*(2+7*a)*a^(t+1)+42*(r:Int)*a=T)
  have hT : T%2=0 := by dsimp [T]; omega
  have hnr := root_remainder_nonzero (m:=m) (n:=n) (by dsimp [m]; omega)
    hn ha hB he
  change ¬(8:Int)∣T-42*(r:Int)*a at hnr
  have hpow := odd_pow' ha t
  change (1≤t ∧ K*2^s+42*(r:Int)*a=T) ∨
    ∃ delta x, 1≤delta ∧ delta≤3 ∧ delta=n-s ∧ 0<x ∧
      K=2^delta*x ∧ a*(42*(r:Int)+x)=T at hsplit
  rcases hsplit with ⟨ht,hlo⟩|⟨d,x,hd1,hd3,hds,hx,hK,hhi⟩
  · have hs1 : s=1 := by
      by_cases h : s=1
      · exact h
      · exfalso
        apply hnr
        rw [←hlo,Int.add_sub_cancel]
        exact Int.dvd_trans (two_dvd' (show 3≤s by omega)) (Int.dvd_mul_left _ _)
    have hC5 : C=5 := by
      rcases hC with h|h
      · exact h
      · exfalso
        apply hnr
        rw [←hlo,Int.add_sub_cancel]
        refine ⟨(2+7*a)*a^t*2^s,?_⟩
        dsimp [K]
        rw [h]
        grind
    exact Or.inl ⟨hC5,hs1,ht,by
      rw [hs1] at hlo
      dsimp [K] at hlo
      rw [hC5] at hlo
      simpa only [Int.pow_one,show (7:Int)*5=35 by decide,Int.mul_comm _ (2:Int),Int.mul_assoc] using hlo⟩
  · have hdo : d%2=1 := by dsimp [n] at hds; omega
    have hdpos : 1≤d := hd1
    have hC8 : C=8 := by
      rcases hC with h|h
      · exfalso
        have hKodd : K%2=1 := by
          dsimp [K]
          rw [h,Int.mul_emod,hpow]
          omega
        have hd2 : (2:Int)^d%2=0 :=
          Int.emod_eq_zero_of_dvd (two_dvd' hd1 : (2:Int)∣2^d)
        rw [hK,Int.mul_emod,hd2] at hKodd
        omega
      · exact h
    have hx2 : x%2=0 := by
      have hh := congrArg (fun y : Int => y%2) hhi
      rw [Int.mul_emod,ha,hT] at hh
      simp only [Int.one_mul] at hh
      omega
    have hd : d=1 := by
      by_cases h : d=1
      · exact h
      · have hd' : d=3 := by omega
        exfalso
        have hh : ¬(16:Int)∣K := leading_not16 ha (Or.inr (Or.inr hC8)) t
        apply hh
        obtain ⟨x',he'⟩ := Int.dvd_iff_emod_eq_zero.mpr hx2
        rw [hK,hd',he']
        exact ⟨x',by grind⟩
    have hxe : x=4*(2+7*a)*a^t := by
      rw [hd] at hK
      dsimp [K] at hK
      rw [hC8] at hK
      grind
    exact Or.inr ⟨hC8,by omega,by
      rw [Int.pow_succ]
      rw [hxe,Int.mul_add] at hhi
      have hh : a*(4*(2+7*a)*a^t)=4*(2+7*a)*(a^t*a) := by ac_rfl
      rw [hh] at hhi
      rw [show a*(42*(r:Int))=42*(r:Int)*a by ac_rfl] at hhi
      omega⟩

#print axioms root_remainder_nonzero
#print axioms root_extremal_split
end BB6.Agent2F321LongTail

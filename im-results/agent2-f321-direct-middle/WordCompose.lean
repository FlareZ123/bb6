import WordEncoding
import WordDyadic
namespace BB6.Agent2F321WordAffine

/-- Compose two consecutive affine words, without expanding either word. -/
def compose (a b : Coeff) : Coeff :=
  ⟨(b.p+b.q)*a.p-b.q,(b.p+b.q)*a.q+b.q,a.cost+b.cost,
    (b.p+b.q)*a.offset-b.q*a.cost+b.offset⟩

theorem compose_initial (a : Coeff) : compose a initial=a := by
  cases a
  simp [compose,initial]

theorem compose_advance (a b : Coeff) (l : Letter) :
    compose a (advance b l)=advance (compose a b) l := by
  cases a with | mk ap aq ac af =>
  cases b with | mk bp bq bc bf =>
  cases l <;>
    simp [compose,advance,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc] <;> omega

theorem compose_fold (a b : Coeff) (v : List Letter) :
    compose a (v.foldl advance b)=v.foldl advance (compose a b) := by
  induction v generalizing b with
  | nil => rfl
  | cons l v ih =>
    rw [List.foldl_cons,ih,compose_advance,List.foldl_cons]

theorem coeffs_append (u v : List Letter) :
    coeffs (u++v)=compose (coeffs u) (coeffs v) := by
  unfold coeffs
  rw [List.foldl_append,compose_fold,compose_initial]

theorem append_scale (u v : List Letter) :
    (coeffs (u++v)).p = (2:Int)^wordWeight v*((coeffs u).p-1)+(coeffs v).p ∧
    (coeffs (u++v)).offset = (2:Int)^wordWeight v*((coeffs u).offset-(coeffs u).cost)
      +(coeffs v).p*(coeffs u).cost+(coeffs v).offset := by
  rw [coeffs_append]
  simp only [compose,coefficient_sum]
  have hs := coefficient_sum v
  constructor
  · rw [Int.mul_sub,Int.mul_one]
    omega
  · rw [Int.mul_sub]
    have hm := congrArg (·*(coeffs u).cost) hs
    rw [Int.add_mul] at hm
    omega

private theorem scale_dvd {n m : Nat} (h : n≤m) :
    (2:Int)^n∣(2:Int)^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1 <;> omega

/-- Once a suffix contains n weighted bits, all earlier digits of
the word coefficient are erased modulo 2^n. Earlier offset information
survives solely through the total prefix cost. -/
theorem append_low {u v : List Letter} {n : Nat} (hn : n≤wordWeight v) :
    (2:Int)^n∣((coeffs (u++v)).p-(coeffs v).p) ∧
    (2:Int)^n∣((coeffs (u++v)).offset-(coeffs v).offset-(coeffs v).p*(coeffs u).cost) := by
  obtain ⟨hp,hf⟩ := append_scale u v
  constructor
  · rw [hp,show 2^wordWeight v*((coeffs u).p-1)+(coeffs v).p-(coeffs v).p =
        (2:Int)^wordWeight v*((coeffs u).p-1) by omega]
    exact Int.dvd_trans (scale_dvd hn) (Int.dvd_mul_right _ _)
  · rw [hf,show 2^wordWeight v*((coeffs u).offset-(coeffs u).cost)+(coeffs v).p*(coeffs u).cost+
        (coeffs v).offset-(coeffs v).offset-(coeffs v).p*(coeffs u).cost =
        (2:Int)^wordWeight v*((coeffs u).offset-(coeffs u).cost) by omega]
    exact Int.dvd_trans (scale_dvd hn) (Int.dvd_mul_right _ _)

/-- Saturated suffix law for the inverse low residue. L is any reduced
target offset; H is the leading anchor shift. -/
theorem suffix_inverse {u v : List Letter} {n : Nat} {L H : Int}
    (hv : ∃ w, v=w++[.high]) (hn : n≤wordWeight v) :
    lowInverse (coeffs (u++v)).p (L+7*(coeffs (u++v)).p*H+7*(coeffs (u++v)).offset) n =
      (lowInverse (coeffs v).p (L+7*(coeffs v).p*H+7*(coeffs v).offset) n
        +7*(coeffs u).cost)%2^n := by
  obtain ⟨w,hw⟩ := hv
  have hvodd : (coeffs v).p%2=1 := hw ▸ high_final_odd w
  have huodd : (coeffs (u++v)).p%2=1 := by rw [hw,←List.append_assoc]; exact high_final_odd _
  let pv := (coeffs v).p
  let pu := (coeffs (u++v)).p
  let fv := (coeffs v).offset
  let fu := (coeffs (u++v)).offset
  let s := (coeffs u).cost
  let M : Int := 2^n
  let K := L+7*pv*H+7*fv
  let Ku := L+7*pu*H+7*fu
  let ell := lowInverse pv K n
  let z := (ell+7*s)%M
  change lowInverse pu Ku n=z
  symm
  have hM : 0<M := Int.pow_pos (by decide)
  apply lowInverse_unique (by have hp := (coeff_pos (u++v)).1; omega) huodd n
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hM)
  obtain ⟨hp,hf⟩ := append_low (u:=u) (v:=v) hn
  change M∣pu-pv at hp
  change M∣fu-fv-pv*s at hf
  have ⟨_,_,hell⟩ := lowInverse_spec (K:=K) hvodd n
  change pv*ell%M=K%M at hell
  have hd : M∣pv*ell-K :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hell)
  have he : pu*(ell+7*s)-Ku =
      (pu-pv)*(ell+7*s-7*H)+(pv*ell-K)-7*(fu-fv-pv*s) := by
    dsimp [K,Ku]
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc]
    rw [show pv*(7*s)=7*(pv*s) by ac_rfl,
        show pu*(7*s)=7*(pu*s) by ac_rfl,
        show pu*(7*H)=7*(pu*H) by ac_rfl,
        show pv*(7*H)=7*(pv*H) by ac_rfl]
    omega
  have hd' : M∣pu*(ell+7*s)-Ku := by
    rw [he]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_trans hp (Int.dvd_mul_right _ _)) hd) (Int.dvd_trans hf (Int.dvd_mul_left _ _))
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd')
  change pu*z%M=Ku%M
  dsimp [z]
  rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]
  exact hm

#print axioms coeffs_append
#print axioms append_scale
#print axioms append_low
#print axioms suffix_inverse
end BB6.Agent2F321WordAffine

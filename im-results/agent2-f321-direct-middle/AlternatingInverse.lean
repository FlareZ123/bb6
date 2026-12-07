import AlternatingSource
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

/-- All literal source guards, including the final Middle reset. -/
def SourceHFHM (A c T e h r b : Nat) : Prop :=
  (c=1∨c=2) ∧ 0<h ∧ 0<r ∧ 0<b ∧ 2≤A ∧
  ∃ a0 d0 a1 d1 a d, Highs h (A-2) c a0 d0 ∧
    Fars r a0 d0 a1 d1 ∧ Highs b a1 d1 a d ∧
    a<d ∧ d<3*a+1 ∧ T=4*(a+2) ∧
    ((e=1 ∧ (d-a)%2=1) ∨ (e=2 ∧ (d-a)%2=0))

/-- The guarded balances use only shifted coordinates of the three
turning points, with the second coordinates eliminated by scale. -/
def HFHM (A c T e h r b : Nat) : Prop :=
  (c=1∨c=2) ∧ 0<h ∧ 0<r ∧ 0<b ∧ 2≤A ∧
  ∃ u z U, let W := 2^h*(c+3); let V := 2^b*z; let R := 4^r
    2≤u ∧ 4≤z ∧ 2≤U ∧ T=4*U ∧
    A+c+3+h=u+W ∧ W+6*r+u=R*u+z ∧ U+V=R*u+z+b ∧
    U+2≤V ∧ V+2<3*U ∧
    ((e=1 ∧ U%2=0) ∨ (e=2 ∧ U%2=1))

private theorem scale_three (h c : Nat) : 3≤2^h*(c+3) := by
  have hp : 1≤2^h := Nat.two_pow_pos h
  have he := Nat.mul_le_mul_right (c+3) hp
  omega

private theorem scale_even {b z : Nat} (hb : 0<b) : (2^b*z)%2=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  omega

theorem hfh_source_iff {A c T e h r b : Nat} :
    HFHM A c T e h r b ↔ SourceHFHM A c T e h r b := by
  constructor
  · rintro ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩
    let W := 2^h*(c+3)
    let V := 2^b*z
    let R := 4^r
    change A+c+3+h=u+W at hpre
    change W+6*r+u=R*u+z at hfar
    change U+V=R*u+z+b at hsum
    change U+2≤V at hlo
    change V+2<3*U at hhi
    let a0 := u-2
    let d0 := W-3
    let a1 := R*u-2
    let d1 := z-3
    let a := U-2
    let d := V-3
    have hu0 : a0+2=u := by dsimp [a0]; omega
    have hW : 3≤W := scale_three h c
    have hd0 : d0+3=W := by dsimp [d0]; omega
    have hR : 1≤R := Nat.pow_pos (by decide)
    have hRu : 2≤R*u := by
      have hh := Nat.mul_le_mul_right u hR
      omega
    have ha1 : a1+2=R*u := by dsimp [a1]; omega
    have hd1 : d1+3=z := by dsimp [d1]; omega
    have ha : a+2=U := by dsimp [a]; omega
    have hd : d+3=V := by dsimp [d]; omega
    have hhpath : Highs h (A-2) c a0 d0 :=
      highs_of_balances (by rw [hd0]) (by omega)
    have hfpath : Fars r a0 d0 a1 d1 :=
      fars_of_balances (by rw [ha1,hu0]) (by omega) (by omega)
    have hbpath : Highs b a1 d1 a d :=
      highs_of_balances (by rw [hd,hd1]) (by omega)
    have he := scale_even (z:=z) hb
    change V%2=0 at he
    refine ⟨hc,hh,hr,hb,hA,a0,d0,a1,d1,a,d,hhpath,hfpath,hbpath,
      by omega,by omega,by omega,?_⟩
    rcases hphase with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · left; omega
    · right; omega
  · rintro ⟨hc,hh,hr,hb,hA,a0,d0,a1,d1,a,d,hhpath,hfpath,hbpath,
      hlo,hhi,hT,hphase⟩
    obtain ⟨hw,hs0⟩ := hhpath.balances
    obtain ⟨hu,hs1⟩ := hfpath.balances
    obtain ⟨hv,hs2⟩ := hbpath.balances
    have hD : 1≤d1 := by cases hfpath <;> omega
    have he := scale_even (z:=d1+3) hb
    rw [←hv] at he
    refine ⟨hc,hh,hr,hb,hA,a0+2,d1+3,a+2,by omega,by omega,by omega,
      hT,by omega,by omega,by omega,by omega,by omega,?_⟩
    rcases hphase with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · left; omega
    · right; omega

/-- For any exact target and positive lengths, the leading turning
point has a unique integer value. No search over actual counter sizes. -/
def denom (r b : Nat) : Nat := 1+2^b*(4^r-1)
def numerator (U c h r b : Nat) : Nat :=
  U+(2^b-1)*(2^h*(c+3)+6*r)

theorem denom_pos (r b : Nat) : 0<denom r b := by unfold denom; omega

theorem eliminate_u {T R U V W u z b r : Nat}
    (hT : 1≤T) (hR : 1≤R) (hv : V=T*z) (hf : W+6*r+u=R*u+z)
    (hs : U+V=R*u+z+b) :
    (1+T*(R-1))*u+b=U+(T-1)*(W+6*r) := by
  let t := T-1
  let q := R-1
  have ht : t+1=T := by dsimp [t]; omega
  have hq : q+1=R := by dsimp [q]; omega
  have e0 : T*z=t*z+z := by rw [←ht,Nat.add_mul,Nat.one_mul]
  have e1 : U+t*z=R*u+b := by rw [hv,e0] at hs; omega
  have e2 : q*u+z=W+6*r := by
    have h := congrArg (·*u) hq
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  have e3 := congrArg (fun x : Nat => t*x) e2
  rw [Nat.mul_add] at e3
  have e4 : T*(q*u)=t*(q*u)+q*u := by
    rw [←ht,Nat.add_mul,Nat.one_mul]
  have e5 : R*u=q*u+u := by rw [←hq,Nat.add_mul,Nat.one_mul]
  change (1+T*q)*u+b=U+t*(W+6*r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,e4]
  omega

theorem u_unique {A c T e h r b : Nat} (hs : HFHM A c T e h r b) :
    ∃ u z U, 2≤u ∧ 4≤z ∧ 2≤U ∧ T=4*U ∧
      denom r b*u+b=numerator U c h r b ∧
      u=(numerator U c h r b-b)/denom r b ∧
      z=2^h*(c+3)+6*r-(4^r-1)*u ∧
      A=u+2^h*(c+3)-(c+3+h) := by
  rcases hs with ⟨hc,hh,hr,hb,hA,u,z,U,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩
  have hTpos : 1≤2^b := Nat.two_pow_pos b
  have hRpos : 1≤4^r := Nat.pow_pos (by decide)
  have he : denom r b*u+b=numerator U c h r b := by
    unfold denom numerator
    exact eliminate_u hTpos hRpos rfl hfar hsum
  have hd : numerator U c h r b-b=denom r b*u := by omega
  have hdiv : u=(numerator U c h r b-b)/denom r b := by
    rw [hd,Nat.mul_comm,Nat.mul_div_cancel _ (denom_pos r b)]
  have hq : (4^r-1)+1=4^r := by omega
  have hq' := congrArg (·*u) hq
  rw [Nat.add_mul,Nat.one_mul] at hq'
  refine ⟨u,z,U,hu,hz,hU,hT,he,hdiv,by omega,by omega⟩

#print axioms hfh_source_iff
#print axioms eliminate_u
#print axioms u_unique
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

def uOf (T c h r b : Nat) : Nat := (numerator (T/4) c h r b-b)/denom r b
def zOf (T c h r b : Nat) : Nat := 2^h*(c+3)+6*r-(4^r-1)*uOf T c h r b
def aOf (T c h r b : Nat) : Nat := uOf T c h r b+2^h*(c+3)-(c+3+h)

/-- A finite arithmetic test, without any quantified counters, for a
specific choice of lengths. All subtractions are checked by the balance
equalities; this is not a necessary-only modular sieve. -/
def candidate (T e c h r b : Nat) : Prop :=
  let U := T/4
  let u := uOf T c h r b
  let z := zOf T c h r b
  let A := aOf T c h r b
  let W := 2^h*(c+3)
  let V := 2^b*z
  let R := 4^r
  (c=1∨c=2) ∧ 0<h ∧ 0<r ∧ 0<b ∧ 2≤A ∧
  2≤u ∧ 4≤z ∧ 2≤U ∧ T=4*U ∧
  A+c+3+h=u+W ∧ W+6*r+u=R*u+z ∧ U+V=R*u+z+b ∧
  U+2≤V ∧ V+2<3*U ∧
  ((e=1 ∧ U%2=0) ∨ (e=2 ∧ U%2=1))

instance (T e c h r b : Nat) : Decidable (candidate T e c h r b) := by
  unfold candidate
  infer_instance

theorem candidate_iff {A c T e h r b : Nat} :
    HFHM A c T e h r b ↔ candidate T e c h r b ∧ A=aOf T c h r b := by
  constructor
  · intro hs
    obtain ⟨u,z,U,hu,hz,hU,hT,he,huEq,hzEq,hAEq⟩ := u_unique hs
    have hUeq : U=T/4 := by omega
    have hu' : u=uOf T c h r b := by
      unfold uOf
      rw [←hUeq,←huEq]
    have hz' : z=zOf T c h r b := by unfold zOf; rw [←hu',←hzEq]
    have hA' : A=aOf T c h r b := by unfold aOf; rw [←hu',←hAEq]
    rcases hs with ⟨hc,hh,hr,hb,hA,u',z',U',hu0,hz0,hU0,hT0,hpre,hfar,hsum,hlo,hhi,hphase⟩
    have hUU : U'=U := by omega
    subst U'
    have hden : denom r b*u'+b=numerator U c h r b := by
      unfold denom numerator
      exact eliminate_u (Nat.two_pow_pos b) (Nat.pow_pos (by decide)) rfl hfar hsum
    have huu : u'=u := by
      apply Nat.eq_of_mul_eq_mul_left (denom_pos r b)
      omega
    subst u'
    have hq : (4^r-1)+1=4^r := by
      have hp : 1≤4^r := Nat.pow_pos (by decide)
      omega
    have hq' := congrArg (·*u) hq
    rw [Nat.add_mul,Nat.one_mul] at hq'
    have hzz : z'=z := by omega
    subst z'
    refine ⟨?_,hA'⟩
    unfold candidate
    rw [←hUeq,←hu',←hz',←hA']
    exact ⟨hc,hh,hr,hb,hA,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩
  · rintro ⟨hs,rfl⟩
    unfold candidate at hs
    rcases hs with ⟨hc,hh,hr,hb,hA,hu,hz,hU,hT,hpre,hfar,hsum,hlo,hhi,hphase⟩
    exact ⟨hc,hh,hr,hb,hA,uOf T c h r b,zOf T c h r b,T/4,hu,hz,hU,hT,
      hpre,hfar,hsum,hlo,hhi,hphase⟩

theorem candidate_source_iff {A c T e h r b : Nat} :
    SourceHFHM A c T e h r b ↔ candidate T e c h r b ∧ A=aOf T c h r b :=
  hfh_source_iff.symm.trans candidate_iff

/-- Exact prefilter for integrality, with an odd divisor. A failed
modular test rejects the length choice before reconstructing counters. -/
theorem candidate_divisibility {T e c h r b : Nat} (hc : candidate T e c h r b) :
    denom r b ∣ numerator (T/4) c h r b-b := by
  have hh : HFHM (aOf T c h r b) c T e h r b := candidate_iff.mpr ⟨hc,rfl⟩
  obtain ⟨u,z,U,hu,hz,hU,hT,he,huEq,hzEq,hAEq⟩ := u_unique hh
  have hUeq : U=T/4 := by omega
  rw [←hUeq]
  exact ⟨u,by omega⟩

#print axioms candidate_iff
#print axioms candidate_source_iff
#print axioms candidate_divisibility
end BB6.Agent2F321AlternatingBudget

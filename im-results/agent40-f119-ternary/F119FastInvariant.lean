import F119FastInverse
import F119LiftUniversal
namespace F119FastInvariant
open F119FastInverse F119InverseTree AffinePeriodLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mod_one_pow {b m p q : Nat} (hm : 1<m) (hp : b^p%m=1) :
    b^(p*q)%m=1 := by
  rw [Nat.pow_mul,Nat.pow_mod,hp,Nat.one_pow,Nat.mod_eq_of_lt hm]

theorem mod_one_sub_dvd {x m : Nat} (h : x%m=1) : m∣x-1 := by
  refine ⟨x/m,?_⟩
  have hh := Nat.mod_add_div x m
  rw [h] at hh
  omega

theorem sub_dvd_mod_one {x m : Nat} (hx : 0<x) (hm : 1<m) (h : m∣x-1) :
    x%m=1 := by
  obtain ⟨t,ht⟩ := h
  have he : x=m*t+1 := by omega
  rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hm]

theorem signed_period (h : Nat) : 3^(2*(h+1))%(3*3^h+1)=1 := by
  let p := 3^(h+1)
  have hp : 3≤p := by
    change 3^1≤3^(h+1)
    exact Nat.pow_le_pow_right (n:=3) (by decide) (by omega)
  have hbase : 3*3^h=p := by simp [p,Nat.pow_succ,Nat.mul_comm]
  rw [hbase,Nat.mul_comm 2 (h+1),Nat.pow_mul]
  change p^2%(p+1)=1
  have hmul : p*(p-1)+p=p*p := by
    calc
      _ = p*((p-1)+1) := by rw [Nat.mul_add, Nat.one_mul]
      _ = _ := by rw [show p-1+1=p by omega]
  have hEq : p*p=(p+1)*(p-1)+1 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [Nat.pow_two,hEq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 1<p+1)]

theorem liftE_lcm (f : Family) (h : Nat) : liftE f h=Nat.lcm f.D (3*3^h+1) := rfl

theorem lift_prod (f : Family) (h : Nat) : mmod f h=liftE f h*liftD f h := by
  unfold mmod liftD
  rw [liftE_lcm,Nat.lcm_mul_gcd]

theorem basePeriod_works (f : Family) (h : Nat) (hD : 1<f.D)
    (hp : 3^f.L%f.D=1) :
    0<basePeriod f h ∧ 3^(f.L*basePeriod f h)%liftE f h=1 := by
  let n := 2*(h+1)
  let M := 3*3^h+1
  have hM : 1<M := by
    have := Nat.pow_pos (a:=3) (n:=h) (by decide : 0<3)
    dsimp [M]
    omega
  have hEll : 1<liftE f h := by
    rw [liftE_lcm]
    exact Nat.lt_of_lt_of_le hD (Nat.le_lcm_left f.D (by omega : 0<M))
  have hDm : 3^(f.L*n)%f.D=1 := mod_one_pow hD hp
  have hMm : 3^(f.L*n)%M=1 := by
    rw [Nat.mul_comm f.L n]
    exact mod_one_pow hM (signed_period h)
  have hdvd : liftE f h∣3^(f.L*n)-1 := by
    rw [liftE_lcm]
    exact Nat.lcm_dvd (mod_one_sub_dvd hDm) (mod_one_sub_dvd hMm)
  have hgood : 3^(f.L*n)%liftE f h=1 :=
    sub_dvd_mod_one (Nat.pow_pos (by decide)) hEll hdvd
  let pred := fun j : Nat => powmod 3 (f.L*(j+1)) (liftE f h)==1
  have hex : pred (n-1)=true := by
    dsimp [pred]
    rw [powmod_eq,show n-1+1=n by dsimp [n]; omega,hgood]
    rfl
  have hpos : n-1<n := by dsimp [n]; omega
  have hfind : ((List.range n).find? pred).isSome := by
    exact List.find?_isSome.mpr ⟨n-1,List.mem_range.mpr hpos,hex⟩
  generalize he : (List.range n).find? pred = res at hfind
  cases res with
  | none => simp at hfind
  | some j =>
    have hj := List.find?_some he
    have hq : basePeriod f h=j+1 := by
      unfold basePeriod
      change ((List.range n).find? pred).getD n+1=j+1
      rw [he]
      rfl
    refine ⟨by omega,?_⟩
    rw [hq]
    simpa [pred,powmod_eq] using hj

theorem modReady_of_period (f : Family) (h : Nat) (hD : 1<f.D)
    (hp : 3^f.L%f.D=1) : ModReady f h := by
  let d := liftD f h
  let ell := liftE f h
  let M := 3*3^h+1
  have hM : 0<M := by dsimp [M]; omega
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hell : 1<ell := by
    dsimp [ell]
    rw [liftE_lcm]
    exact Nat.lt_of_lt_of_le hD (Nat.le_lcm_left f.D hM)
  have hdiv : d∣ell := by
    dsimp [d,ell]
    rw [liftE_lcm]
    exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _)
  have hm := lift_prod f h
  obtain ⟨hq,hper⟩ := basePeriod_works f h hD hp
  let B := powmod 3 (f.L*basePeriod f h) (mmod f h)
  have hB : B%ell=1 := by
    dsimp [B,ell]
    rw [powmod_eq,Nat.mod_mod_of_dvd _ (show liftE f h∣mmod f h from ⟨d,hm⟩)]
    exact hper
  have hB' : B=1+ell*(B/ell) := by
    have hh := Nat.mod_add_div B ell
    rw [hB] at hh
    exact hh.symm
  have hcoeff : liftB f h=B/ell := by
    change (B-1)/ell=B/ell
    have he : B-1=ell*(B/ell) := by omega
    rw [he,Nat.mul_div_cancel_left _ (by omega : 0<ell)]
  refine ⟨hd,by omega,hdiv,hm,hq,?_,?_⟩
  · change B=1+ell*liftB f h
    rw [hcoeff]
    exact hB'
  · intro j
    exact linReady_of_pos hd

#print axioms modReady_of_period
end F119FastInvariant

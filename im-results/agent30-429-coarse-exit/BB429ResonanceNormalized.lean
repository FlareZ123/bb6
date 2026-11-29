import BB429ResonanceMidSource
import BB429ResonanceOddAffine

namespace BB429.CoarseExit
set_option maxHeartbeats 15000000

/-- Exact ordinary burst from a first-cancellation midpoint of rank zero
    modulo four. This makes the phase at the later second resonance true. -/
theorem small_even_burst_data
    (p : State) (s j : Nat)
    (he : p.2%2=0) (hmod : Vc p%12=0)
    (hu : Uc p≤108*(16:Int)^s)
    (hV : 33≤Vc p-216*(16:Int)^(j+s)) :
    let K := 4*j+1
    let I := 2*s+1
    let P := (2:Int)^K
    let y := Vc p-216*(16:Int)^(j+s)+9*(K:Int)
    ∃ q, run K p=some q ∧ q.2%2=1 ∧ phaseOf q=false ∧
      Uc q=Uc p*P ∧ Vc q=27*(4:Int)^I*P+y ∧ (4:Int)^I*P=8*(16:Int)^(j+s) := by
  obtain ⟨a,b⟩ := p
  let K := 4*j+1
  let I := 2*s+1
  let P := 2^K
  let u := (a+3)*P-3
  let R := 2*a+b+3*K
  let w := R-2*u
  let y := Vc (a,b)-216*(16:Int)^(j+s)+9*(K:Int)
  have hP : 1≤P := Nat.pow_pos (by decide)
  have hU : u+3=(a+3)*P := by
    have h := Nat.le_mul_of_pos_right (a+3) (by omega : 0<P)
    dsimp [u]; omega
  have hA : a+3≤18*16^s := by
    simp [Uc] at hu
    have hp : ((16^s:Nat):Int)=(16:Int)^s := by push_cast; rfl
    rw [←hp] at hu
    omega
  have hR : 72*16^(j+s)≤2*a+b := by
    simp [Vc] at hV
    have hp : ((16^(j+s):Nat):Int)=(16:Int)^(j+s) := by push_cast; rfl
    rw [←hp] at hV
    omega
  have hB : 2*u≤R := by
    have h := Nat.mul_le_mul_right (16^j) hA
    have hp : P=16^j*2 := by
      dsimp [P,K]
      rw [Nat.pow_add,Nat.pow_mul]
    have hx : 16^(j+s)=16^j*16^s := Nat.pow_add ..
    rw [hp] at hU
    have heq : (a+3)*(16^j*2)=2*((a+3)*16^j) := by grind +ring
    have heq' : 18*16^s*16^j=18*(16^j*16^s) := by grind +ring
    rw [heq] at hU
    rw [heq'] at h
    rw [hx] at hR
    dsimp [R]
    omega
  have hr : 2*u+w=R := by dsimp [w]; omega
  have hburst : run K (a,b)=some (u,w) := by
    apply BB429.LowReturnBand.section_burst
    · exact hU
    · simpa [R] using hr
  have hp : w%2=1 := by
    simp only [Prod.snd] at he
    dsimp [R,K] at hr
    omega
  have hUc : Uc (u,w)=Uc (a,b)*(P:Int) := by
    have h := congrArg (fun z : Nat => (z:Int)) hU
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at h
    simp [Uc]
    grind +ring
  have hV' : Vc (u,w)=(27*4^I)*(P:Int)+y := by
    have h := congrArg (fun z : Nat => (z:Int)) hr
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at h
    have hpow : (27:Int)*4^I*(P:Int)=216*16^(j+s) := by
      dsimp [I,P,K]
      push_cast
      rw [Int.pow_add (4:Int) (2*s) 1,Int.pow_mul,Int.pow_add (2:Int) (4*j) 1,Int.pow_mul,Int.pow_add]
      change 27*((16:Int)^s*4)*((16:Int)^j*2)=216*((16:Int)^j*(16:Int)^s)
      grind +ring
    rw [hpow]
    simp [Vc,y]
    dsimp [R] at h
    push_cast at h
    omega
  have hphase : phaseOf (u,w)=false := by
    simp [Vc] at hmod
    have hRmod : R%4=3 := by dsimp [R,K]; omega
    simp [phaseOf]
    omega
  have hscale : (4:Int)^I*(P:Int)=8*(16:Int)^(j+s) := by
    dsimp [I,P,K]
    push_cast
    rw [Int.pow_add (4:Int) (2*s) 1,Int.pow_mul,Int.pow_add (2:Int) (4*j) 1,Int.pow_mul,Int.pow_add]
    change ((16:Int)^s*4)*((16:Int)^j*2)=8*((16:Int)^j*(16:Int)^s)
    grind +ring
  refine ⟨(u,w),hburst,hp,hphase,?_,?_,?_⟩
  · push_cast at hUc; exact hUc
  · push_cast at hV'; exact hV'
  · push_cast at hscale; exact hscale

end BB429.CoarseExit

namespace BB429.CoarseExit
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

/-- Uniform large-scale closure of the full normalized deviation interval,
    including both Cantor parities. The explicit threshold is deliberately
    coarse and avoids word or scale enumeration. -/
theorem prepared_normalized_large (h m d : Nat)
    (hdlo : 216*16^h≤d) (hdhi : d≤234*16^h) (hd4 : d%4=2)
    (hm1 : 8192*(h+1)≤m) (hm2 : 4096*(d+(h+2)+1)*16^(h+2)≤m) :
    ∃ k t, 0<k ∧ k≤16*m+4*h+15 ∧ run k (prepared m d)=some t ∧ isSection t := by
  let s := h+2
  have hscale : 16^s=256*16^h := by dsimp [s]; rw [Nat.pow_add]; omega
  have hdsmall : d≤16^s := by omega
  have h16h : 1≤16^h := Nat.pow_pos (by decide)
  have hd : 6≤d := by omega
  have hhs : h≤16^h := by have hh := scale_ge h; omega
  have hsmall : 36*s≤3*d+42 := by dsimp [s]; omega
  have hm : 32*(s+1)≤m := by dsimp [s]; omega
  by_cases hd27 : d%27=18
  · let q := m/4
    let t := m%4
    let j := 4*q+t-s
    let j2 := 3*q+t
    have hq : 8*(s+1)≤q := by dsimp [q]; omega
    have ht : t<4 := by dsimp [t]; omega
    have hjs : j+s=m := by dsimp [j,q,t]; omega
    obtain ⟨hj,hrel,hsep,hU2,hsep2⟩ := parity_large_budgets s q t d hq ht hdsmall
    have hj2 : j2+q=m := by dsimp [j2]; omega
    obtain ⟨u,hc,hg⟩ := prepared_parity_cycle_data s j d hdsmall
    have hm2' : 4096*(d+s+1)*16^s≤j+s := by rw [hjs]; exact hm2
    rcases prepared_resonant_midpoint s j d u hd hd4 hd27 hsmall hm2' hc hg hsep with hearly|hmid
    · obtain ⟨k,v,hk,hkn,hr,hs⟩ := hearly
      rw [hjs] at hkn hr
      exact ⟨k,v,hk,by omega,hr,hs⟩
    · obtain ⟨p,hpre,he,hmod,hR,haL,haH,hYl,hYh,hU,hY⟩ := hmid
      rw [hjs] at hpre hYl hYh hY
      have hjI : (j:Int)+(s:Int)=(m:Int) := by exact_mod_cast hjs
      rw [hjI] at haL haH hYl hYh
      let K := 4*j2+1
      let I := 2*q+1
      let P : Int := (2:Int)^K
      let Y0 := Vc p-216*(16:Int)^m
      let Y := lowY d j+84*(s:Int)+33
      let y := Y0+9*(K:Int)
      have hV : 33≤Y0 := by dsimp [Y0]; omega
      change 2*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+27≤108*(16:Int)^q at hU2
      have hUp : Uc p≤108*(16:Int)^q := by omega
      obtain ⟨v,hburst,ho,hph,hu,hv,hsc⟩ := small_even_burst_data p q j2 he hR hUp (by rw [hj2]; exact hV)
      rw [hj2] at hv hsc
      change run K p=some v at hburst
      change Uc v=Uc p*P at hu
      change Vc v=27*(4:Int)^I*P+y at hv
      change (4:Int)^I*P=8*(16:Int)^m at hsc
      have hy : 27≤y := by dsimp [y]; omega
      have hyb : y≤Y+9*(K:Int) := by dsimp [y,Y,Y0]; omega
      have hsep' : 3*cap (budget 0 y (I+4)) (I+4)+39<P := by
        have hb : budget 0 y (I+4)≤budget 0 (Y+9*(K:Int)) (I+4) := by simp [budget]; omega
        have hh := Int.mul_le_mul_of_nonneg_left hb (show 0≤(5:Int)^(I+4) from Int.pow_nonneg (by decide))
        rw [←cap_eq,←cap_eq] at hh
        have hs' : 3*cap (budget 0 (Y+9*(K:Int)) (I+4)) (I+4)+39<P := by
          dsimp [I,P,Y,K]
          rw [show 2*q+1+4=2*q+5 by omega]
          exact hsep2
        omega
      have htime : K+2*I=4*m+3 := by dsimp [K,I]; omega
      rcases hmod with hm0|hm12
      · have hT : 1≤(16:Int)^h := by have hh := Int.pow_pos (m:=h) (show (0:Int)<16 by decide); omega
        have hTm := Int.mul_le_mul_of_nonneg_right hT (show 0≤(m:Int) by omega)
        simp only [Int.one_mul] at hTm
        have hdloI : 216*(16:Int)^h≤(d:Int) := by exact_mod_cast hdlo
        have hdhiI : (d:Int)≤234*(16:Int)^h := by exact_mod_cast hdhi
        have ha : 18<Uc p := by
          have h := Int.mul_le_mul_of_nonneg_right (show (6:Int)≤(d:Int) by omega) (show 0≤(m:Int) by omega)
          grind +ring
        have hyform : y=Y0+36*(m:Int)+27-18*(I:Int) := by dsimp [y,K,I]; omega
        have hband := odd_band_data_of_affine m h I d (Uc p) Y0 y hm1 hdloI hdhiI (by omega) (by omega) hYl hYh hyform
        have hph' : phaseOf v=decide (I%2=0) := by dsimp [I]; simpa using hph
        obtain ⟨k,w,hk,hkn,hr,hs⟩ := return_from_exact_burst_odd_band v I m h (Uc p) P y ho hy hu hv hsep' ha hm0 hph' hsc hband
        refine ⟨8*m+4+K+k,w,by omega,by omega,?_,hs⟩
        rw [run_add,run_add,hpre,Option.bind_some,hburst,Option.bind_some,hr]
      · obtain ⟨k,w,hk,hkn,hr,hs⟩ := return_from_exact_burst v I (Uc p) P y ho hy hu hv hsep' (exact_burst_mod24 _ I hm12)
        refine ⟨8*m+4+K+k,w,by omega,by omega,?_,hs⟩
        rw [run_add,run_add,hpre,Option.bind_some,hburst,Option.bind_some,hr]
  · have hgood : (∀ e : Nat → Bool, (d:Int)≠18+216*word4 e (2*s)) ∨ lowDigitSum (((d:Int)-18)/216) s%2=0 := by
      left
      intro e he
      omega
    obtain ⟨k,t,hk,hkn,hr,hs⟩ := prepared_large_except_odd_digits s m d hm hd hd4 hdsmall hgood
    exact ⟨k,t,hk,by omega,hr,hs⟩

/-- In particular the single even-position digit gives infinitely many odd
    parity deviations closed beyond the same explicit scale threshold. -/
theorem prepared_single_even_digit_large (h m : Nat)
    (hm1 : 8192*(h+1)≤m)
    (hm2 : 4096*((18+216*16^h)+(h+2)+1)*16^(h+2)≤m) :
    ∃ k t, 0<k ∧ k≤16*m+4*h+15 ∧ run k (prepared m (18+216*16^h))=some t ∧ isSection t := by
  have h16 : 1≤16^h := Nat.pow_pos (by decide)
  exact prepared_normalized_large h m (18+216*16^h) (by omega) (by omega) (by omega) hm1 hm2

end BB429.CoarseExit

#print axioms BB429.CoarseExit.small_even_burst_data
#print axioms BB429.CoarseExit.prepared_normalized_large
#print axioms BB429.CoarseExit.prepared_single_even_digit_large

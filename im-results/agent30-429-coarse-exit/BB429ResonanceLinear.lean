import BB429ResonanceNormalized
import BB429ResonanceMidSharp
import BB429ResonanceOddDigitAffine

namespace BB429.CoarseExit
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

/-- Entire first normalized interval with linear threshold. -/
theorem prepared_normalized_linear (h m d : Nat)
    (hdlo : 216*16^h≤d) (hdhi : d≤234*16^h) (hd4 : d%4=2)
    (hmLinear : 1024*d≤m) :
    ∃ k t, 0<k ∧ k≤16*m+4*h+15 ∧ run k (prepared m d)=some t ∧ isSection t := by
  let s := h+2
  have hscale : 16^s=256*16^h := by dsimp [s]; rw [Nat.pow_add]; omega
  have hdsmall : d≤16^s := by omega
  have h16h : 1≤16^h := Nat.pow_pos (by decide)
  have hd : 6≤d := by omega
  have hhs : h≤16^h := by have hh := scale_ge h; omega
  have hsStrong := scale_ge h
  have hm1 : 8192*(h+1)≤m := by omega
  have hT : 1≤(16:Int)^h := by have hh := Int.pow_pos (m:=h) (show (0:Int)<16 by decide); omega
  have hdloI : 216*(16:Int)^h≤(d:Int) := by exact_mod_cast (show 216*16^h≤d by omega)
  have hdhiI : (d:Int)≤936*(16:Int)^h := by exact_mod_cast (show d≤936*16^h by omega)
  have hsT : (s:Int)≤3*(16:Int)^h := by
    have hh : s≤3*16^h := by dsimp [s]; omega
    exact_mod_cast hh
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
    have hmLinear' : 1024*(d:Int)≤(j:Int)+(s:Int) := by
      have hh : 1024*d≤j+s := by rw [hjs]; exact hmLinear
      exact_mod_cast hh
    rcases prepared_resonant_midpoint_linear s j d u hd hd4 hd27 hj ((16:Int)^h) hT hdloI hdhiI hsT hmLinear' hc hg hsep with hearly|hmid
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
          have hh := Int.mul_le_mul_of_nonneg_right (show (16:Int)^h≤(d:Int) by omega) (show 0≤(m:Int) by omega)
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


/-- Entire odd-leading normalized interval with linear threshold. -/
theorem prepared_odd_digit_linear (h m d : Nat)
    (hdlo : 864*16^h≤d) (hdhi : d≤936*16^h) (hd4 : d%4=2)
    (hmLinear : 1024*d≤m) :
    ∃ k t, 0<k ∧ k≤16*m+4*h+15 ∧ run k (prepared m d)=some t ∧ isSection t := by
  let s := h+3
  have hscale : 16^s=4096*16^h := by dsimp [s]; rw [Nat.pow_add]; omega
  have hdsmall : d≤16^s := by omega
  have h16h : 1≤16^h := Nat.pow_pos (by decide)
  have hd : 6≤d := by omega
  have hhs : h≤16^h := by have hh := scale_ge h; omega
  have hsStrong := scale_ge h
  have hm1 : 8192*(h+1)≤m := by omega
  have hT : 1≤(16:Int)^h := by have hh := Int.pow_pos (m:=h) (show (0:Int)<16 by decide); omega
  have hdloI : 216*(16:Int)^h≤(d:Int) := by exact_mod_cast (show 216*16^h≤d by omega)
  have hdhiI : (d:Int)≤936*(16:Int)^h := by exact_mod_cast (show d≤936*16^h by omega)
  have hsT : (s:Int)≤3*(16:Int)^h := by
    have hh : s≤3*16^h := by dsimp [s]; omega
    exact_mod_cast hh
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
    have hmLinear' : 1024*(d:Int)≤(j:Int)+(s:Int) := by
      have hh : 1024*d≤j+s := by rw [hjs]; exact hmLinear
      exact_mod_cast hh
    rcases prepared_resonant_midpoint_linear s j d u hd hd4 hd27 hj ((16:Int)^h) hT hdloI hdhiI hsT hmLinear' hc hg hsep with hearly|hmid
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
        have hdloI : 864*(16:Int)^h≤(d:Int) := by exact_mod_cast hdlo
        have hdhiI : (d:Int)≤936*(16:Int)^h := by exact_mod_cast hdhi
        have ha : 18<Uc p := by
          have h := Int.mul_le_mul_of_nonneg_right (show (6:Int)≤(d:Int) by omega) (show 0≤(m:Int) by omega)
          have hh := Int.mul_le_mul_of_nonneg_right (show (16:Int)^h≤(d:Int) by omega) (show 0≤(m:Int) by omega)
          grind +ring
        have hyform : y=Y0+36*(m:Int)+27-18*(I:Int) := by dsimp [y,K,I]; omega
        have hband := odd_digit_band_data_of_affine m h I d (Uc p) Y0 y hm1 hdloI hdhiI (by omega) (by omega) hYl hYh hyform
        have hph' : phaseOf v=decide (I%2=0) := by dsimp [I]; simpa using hph
        obtain ⟨k,w,hk,hkn,hr,hs⟩ := return_from_exact_burst_odd_digit_band v I m h (Uc p) P y ho hy hu hv hsep' ha hm0 hph' hsc (by omega) hband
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


#print axioms BB429.CoarseExit.prepared_normalized_linear
#print axioms BB429.CoarseExit.prepared_odd_digit_linear
end BB429.CoarseExit

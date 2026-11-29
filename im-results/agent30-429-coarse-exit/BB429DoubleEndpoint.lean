import BB429ThirdLarge
import BB429DoubleBounds

namespace BB429.CoarseExit
open BB429.DoubleResonance
set_option maxHeartbeats 20000000

/-- Actual double-resonance traces at scale m>=24 and c<=m return to a
    section within 8m+28 further accelerator steps whenever their exact
    third Cantor obstruction is absent. The polynomial error bounds
    discharge the entire next cycle and separation budget. -/
theorem actual_double_large_return (s j I K : Nat) (d P P2 : Int)
    (U V U2 V2 : Nat → Int) (e ph e2 ph2 : Nat → Bool) (q p : State)
    (hres : d=18+216*word4 (fun k=> !e k) (2*s))
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2)) (hstart : ph 0=true)
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33)
    (hres2 : Uc q=18+54*word4 e2 I) (ha : Uc q%24=0)
    (hK : K+2*I=4*(j+s)+3)
    (hU2 : U2 0=Uc q*P2)
    (hV2 : V2 0=(27*(4:Int)^I)*P2+(Vc q-lowR s*P)+9*(K:Int))
    (hs2 : PhaseBlocks U2 V2 e2 ph2 I) (hstart2 : ph2 0=decide (I%2=0))
    (hpU : Uc p=U2 I) (hpV : Vc p=V2 I)
    (hm : 24≤j+s) (hcm : 1+12*value (digits (fun k=> !e k) (2*s))≤(j:Int)+(s:Int))
    (hP2 : P2=(2:Int)^K) (hphase : phaseOf p=true)
    (hthird : ∀ D : List Bool, (p.2:Int)-(p.1:Int)-12≠72+216*value D) :
    ∃ k t, 0<k ∧ k≤8*(j+s)+28 ∧ run k p=some t ∧ isSection t := by
  let C := digits (fun k=> !e k) (2*s)
  let B := digits e2 I
  let c := 1+12*value C
  let m := j+s
  let delta := (p.2:Int)-(p.1:Int)-12
  let z := Vc p-(27*(4:Int)^I)*P2
  obtain ⟨hscale,hnum,hd8,hz,hdelta⟩ := actual_double_resonance_full s j I K d P P2 U V U2 V2 e ph e2 ph2 q p
    hres hz ht hf hU hV hs hstart hUq hVq hres2 ha hK hU2 hV2 hs2 hstart2 hpU hpV
  -- Explicitly normalize the two scale casts and the second word length.
  have hmcast : (m:Int)=(j:Int)+(s:Int) := by simp [m]
  have hcm' : c≤(m:Int) := by dsimp [c,C,m]; push_cast; exact hcm
  have hI : 2*(B.length:Int)≤4*(m:Int)+3 := by
    dsimp [B,m]; rw [digits_length]; push_cast; omega
  rw [←hmcast] at hscale hz hdelta
  have hb := double_error_bounds C B m c z delta (by dsimp [m]; omega) rfl hcm' hI hscale hz hdelta
  let a := m/4
  let t := m%4
  have ha6 : 6≤a := by dsimp [a,m]; omega
  have ht4 : t<4 := by dsimp [t]; omega
  have hm4 : m=4*a+t := by dsimp [a,t]; omega
  have hcube := cubic_scale_bound a t ha6 ht4
  rw [←hm4] at hcube
  have hM0 : 0≤(m:Int) := by omega
  have hcub : c*(m:Int)*(m:Int)≤(m:Int)^3 := by
    have h := Int.mul_le_mul_of_nonneg_right hcm' (Int.mul_nonneg hM0 hM0)
    grind +ring
  have hlin : (315:Int)*(m:Int)≤512*(m:Int)^3 := by
    have hm1 : 1≤(m:Int) := by dsimp [m]; omega
    have h1 := Int.mul_le_mul_of_nonneg_left hm1 hM0
    have h2 := Int.mul_le_mul_of_nonneg_right (show (m:Int)≤(m:Int)*(m:Int) by simpa using h1) hM0
    have he : (m:Int)*(m:Int)*(m:Int)=(m:Int)^3 := by grind +ring
    rw [he] at h2
    omega
  have hdeltaHi : delta≤(16:Int)^a := by
    have hh := Int.mul_le_mul_of_nonneg_left hcub (by decide : (0:Int)≤512)
    have h' := hb.2.1
    rw [show 512*c*(m:Int)*(m:Int)=512*(c*(m:Int)*(m:Int)) by grind +ring] at h'
    omega
  have hzHi : z≤(16:Int)^a := by have h := hb.2.2.2; omega
  let D := delta.toNat
  have hdD : (D:Int)=delta := by dsimp [D]; exact Int.toNat_of_nonneg (by have h:=hb.1; omega)
  have hstate : p=(p.1,p.1+12+D) := by
    have h := hb.1
    dsimp [delta] at hdD h
    apply Prod.ext
    · rfl
    · simp; omega
  have hD6 : 6≤D := by have h:=hb.1; omega
  have hD8 : D%8=0 := by
    change delta%8=0 at hd8
    omega
  have hDhi : D≤16^a := by exact_mod_cast (show (D:Int)≤(16:Int)^a by omega)
  have hph : (p.1+1)%4=D%4 := by
    have hh := hphase
    rw [hstate] at hh
    simp [phaseOf] at hh
    omega
  have hpow : (27*(4:Int)^I)*P2=216*(16:Int)^m := by
    rw [hP2]
    have h4 : (4:Int)^I=2^(2*I) := by rw [Int.pow_mul]; rfl
    have h16 : (16:Int)^m=2^(4*m) := by rw [Int.pow_mul]; rfl
    rw [h4,h16]
    have he : 2*I+K=4*m+3 := by dsimp [m]; omega
    rw [Int.mul_assoc,←Int.pow_add,he,Int.pow_add]
    grind +ring
  have hV' : Vc (p.1,p.1+12+D)=216*(16:Int)^(a+(3*a+t))+z := by
    have he : a+(3*a+t)=m := by omega
    rw [he,←hpow,←hstate]
    dsimp [z]; omega
  have hres' : ∀ f : Nat → Bool, (D:Int)≠72+216*word4 f (2*a) := by
    intro f
    rw [hdD,←digits_word4]
    exact hthird (digits f (2*a))
  obtain ⟨k,q',hk,hkn,hrun,hq'⟩ := double_endpoint_large_return p.1 D a t z ha6 ht4 hD6 hD8 hph hDhi hb.2.2.1 hzHi hV' hres'
  refine ⟨k,q',hk,by omega,?_,hq'⟩
  rw [hstate]
  exact hrun

#print axioms actual_double_large_return
end BB429.CoarseExit

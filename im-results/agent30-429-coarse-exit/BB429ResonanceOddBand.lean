import BB429Resonance234Close

namespace BB429.CoarseExit

set_option maxHeartbeats 8000000

/-- Scalar sufficient conditions for the true-phase geometric exit after
    an ordinary second Cantor resonance. T is an integral scale shift,
    H=4^i, B is the nonempty minimal Cantor word, y is its initial V error,
    x,z are its endpoint errors, and d is its physical low-side deviation. -/
theorem odd_resonance_band_arith
    (T H B y E x z d : Int)
    (hT : 1≤T) (hB : 4≤B) (hHlo : 3*B≤H) (hHhi : H≤4*B)
    (hy : 27≤y) (hE : y≤E)
    (hl : 37*B≤2*T*(y-27)) (hh : T*E≤22*B)
    (hxlo : (-2*E+6)*B≤x) (hxhi : x≤(-2*y+54)*B)
    (hzlo : y≤z) (hzhi : z≤E)
    (hd : 6*d=2*z-3*x-18) :
    6≤d ∧ 37*H*H≤32*T*d ∧ 3*T*d≤8*H*H := by
  have hB0 : 0≤B := by omega
  have hH0 : 0≤H := by omega
  have hT0 : 0≤T := by omega
  have hdl : 6*((y-27)*B)≤6*d := by
    rw [hd]
    grind +ring
  have hdl' : (y-27)*B+6≤d := by
    rw [hd] at hdl
    have h1 : 6*((y-27)*B)+36≤2*z-3*x-18 := by grind +ring
    omega
  have hnon : 0≤(y-27)*B := Int.mul_nonneg (by omega) hB0
  have hd0 : 6≤d := by omega
  have hlB := Int.mul_le_mul_of_nonneg_right hl hB0
  have hdT := Int.mul_le_mul_of_nonneg_left (show (y-27)*B≤d by omega) hT0
  have hlow : 37*B*B≤2*T*d := by grind +ring
  have hH2 : H*H≤16*B*B := by
    have ha := Int.mul_le_mul_of_nonneg_left hHhi hH0
    have hb := Int.mul_le_mul_of_nonneg_right hHhi (show 0≤4*B by omega)
    grind +ring
  have hlow2 : 37*H*H≤32*T*d := by grind +ring
  have hdu : 6*d≤6*E*B+2*E := by rw [hd]; grind +ring
  have hduT := Int.mul_le_mul_of_nonneg_left hdu hT0
  have hhiB := Int.mul_le_mul_of_nonneg_right hh hB0
  have hBsq : 4*B≤B*B := by
    have h := Int.mul_le_mul_of_nonneg_right hB hB0
    exact h
  have hupper : T*d≤24*B*B := by grind +ring
  have hH2' : 9*B*B≤H*H := by
    have ha := Int.mul_le_mul_of_nonneg_right hHlo (show 0≤3*B by omega)
    have hb := Int.mul_le_mul_of_nonneg_left hHlo hH0
    grind +ring
  have hupper2 : 3*T*d≤8*H*H := by grind +ring
  exact ⟨hd0,hlow2,hupper2⟩

/-- The scalar band implies the three exact low-side cycle inequalities.
    All cancellation occurs over integers, before converting to natural
    coordinates. No simulation or enumeration of the resonant word. -/
theorem odd_resonance_physical_from
    (hreturn : ∀ j u d : Nat, 6≤d → d%2=0 → (u+1)%4=d%4 →
       16*(d*16^j)+21≤3*u+d+24*j →
       3*u+d+24*j≤64*(d*16^j)+3 →
       128*(d*16^j)≤5*(3*u+d+24*j)+99 →
       run (4*j+6) (LowReturnBand.phase u d)=some (11,3*u+d+24*j+37))
    (u w X J : Nat) (T H B y E x z : Int)
    (hX : 1≤X) (hJ : 1≤J) (hT : 1≤T) (hB : 4≤B)
    (hHlo : 3*B≤H) (hHhi : H≤4*B)
    (hy : 27≤y) (hE : y≤E)
    (hl : 37*B≤2*T*(y-27)) (hh : T*E≤22*B)
    (hxlo : (-2*E+6)*B≤x) (hxhi : x≤(-2*y+54)*B)
    (hzlo : y≤z) (hzhi : z≤E)
    (hU : Uc (u,w)=144*(X:Int)+x)
    (hV : Vc (u,w)=216*(X:Int)+z)
    (hph : phaseOf (u,w)=true) (hu : u%2=1)
    (hscale : (16:Int)^J*H*H=T*(X:Int))
    (hmargin : z+72*(J:Int)≤6*(X:Int)+36) :
    ∃ q, run (4*J+6) (u,w)=some (11,q) := by
  let dI : Int := (w:Int)-(u:Int)-12
  have hd : 6*dI=2*z-3*x-18 := by
    simp [Uc,Vc] at hU hV
    dsimp [dI]
    omega
  obtain ⟨hd6,hlo,hhi⟩ := odd_resonance_band_arith T H B y E x z dI hT hB hHlo hHhi hy hE hl hh hxlo hxhi hzlo hzhi hd
  let d : Nat := dI.toNat
  have hdc : (d:Int)=dI := Int.toNat_of_nonneg (by omega)
  have hwd : w=u+12+d := by dsimp [dI] at hdc; omega
  have hd6N : 6≤d := by omega
  have hrmod : (2*u+w)%4=1 := by simpa [phaseOf] using hph
  have he : d%2=0 := by omega
  have hp : (u+1)%4=d%4 := by omega
  let D : Int := dI*(16:Int)^J
  let C : Int := 3*(u:Int)+dI+24*(J:Int)
  have hC : 3*C=216*(X:Int)+z-36+72*(J:Int) := by
    dsimp [C,dI]
    simp [Vc] at hV
    omega
  have hClo : 72*(X:Int)≤C := by omega
  have hChi : C≤74*(X:Int) := by omega
  have hP0 : 0≤(16:Int)^J := Int.pow_nonneg (by decide)
  have hlow := Int.mul_le_mul_of_nonneg_right hlo hP0
  have hhigh := Int.mul_le_mul_of_nonneg_right hhi hP0
  have h1 : T*(37*(X:Int))≤T*(32*D) := by dsimp [D]; grind +ring
  have h2 : T*(3*D)≤T*(8*(X:Int)) := by dsimp [D]; grind +ring
  have hDlo : 37*(X:Int)≤32*D := Int.le_of_mul_le_mul_left h1 (by omega)
  have hDhi : 3*D≤8*(X:Int) := Int.le_of_mul_le_mul_left h2 (by omega)
  have hDN : (↑(d*16^J):Int)=D := by dsimp [D]; push_cast; rw [hdc]
  have hCN : (↑(3*u+d+24*J):Int)=C := by dsimp [C]; push_cast; rw [hdc]
  have h1N : 16*(d*16^J)+21≤3*u+d+24*J := by
    have h : 16*D+21≤C := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h2N : 3*u+d+24*J≤64*(d*16^J)+3 := by
    have h : C≤64*D+3 := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h3N : 128*(d*16^J)≤5*(3*u+d+24*J)+99 := by
    have h : 128*D≤5*C+99 := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h := hreturn J u d hd6N he hp h1N h2N h3N
  refine ⟨3*u+d+24*J+37,?_⟩
  simpa [LowReturnBand.phase,hwd] using h

/-- A positive ordinary second resonance can be reduced to a minimal
    nonempty suffix, preserving its actual endpoint errors. -/
theorem odd_resonance_minimal_errors
    (I n : Nat) (P a y : Int) (U V : Nat → Int) (e ph : Nat → Bool)
    (hIn : I≤n) (ha : 18<a) (hres : a=18+54*word4 e I)
    (hU : U 0=a*P) (hV : V 0=(27*(4:Int)^I)*P+y)
    (hs : PhaseBlocks U V e ph n) :
    ∃ i : Nat, 1≤i ∧ i≤I ∧
      let B := (a-18)/54
      let H := (4:Int)^i
      let y' := y+18*((I-i:Nat):Int)
      let x := U I-(18*(4:Int)^I)*P
      let z := V I-(27*(4:Int)^I)*P
      (4:Int)^(i-1)≤B ∧ 3*B+1≤H ∧ H≤4*B ∧
      y'+18*(i:Int)≤z ∧ z≤y'+42*(i:Int) ∧
      (-2*(y'+42*(i:Int))+6)*B≤x ∧ x≤(-2*y'+54)*B := by
  have hb : 0<word4 e I := by omega
  obtain ⟨j,i,hji,hi,hfalse,hfirst,hword⟩ := word4_positive_minimal_suffix e I hb
  let P' : Int := (4:Int)^j*P
  let r' : Int := 27*(4:Int)^i
  let y' : Int := y+18*(j:Int)
  let U' : Nat → Int := fun k => U (j+k)
  let V' : Nat → Int := fun k => V (j+k)
  let e' : Nat → Bool := fun k => e (j+k)
  let ph' : Nat → Bool := fun k => ph (j+k)
  have hjn : j≤n := by omega
  have hiN : i≤n-j := by omega
  have hs' : PhaseBlocks U' V' e' ph' (n-j) := phaseBlocks_drop U V e ph n j hjn hs
  obtain ⟨hUj,hVj⟩ := phaseBlocks_false_prefix_values U V e ph n j hjn hs hfalse
  have hpow : (4:Int)^I=(4:Int)^j*(4:Int)^i := by rw [←Int.pow_add]; congr; omega
  have hU' : U' 0=a*P' := by dsimp [U',P']; rw [hUj,hU]; grind +ring
  have hV' : V' 0=r'*P'+y' := by dsimp [V',r',P',y']; rw [hVj,hV,hpow]; grind +ring
  have hB : (a-18)/54=word4 e' i := by dsimp [e']; rw [←hword]; omega
  have hlead : lead r' a e' i=18*(4:Int)^i := by
    rw [lead_word4]
    have hr : a=18+54*word4 e' i := by dsimp [e']; rw [←hword]; exact hres
    dsimp [r']; rw [hr]; grind +ring
  have herr := phase_error_bounds P' r' a y' (n-j) U' V' e' ph' hU' hV' hs' i hiN
  rw [hlead] at herr
  have hfirst' : e' 0=true := by simpa [e'] using hfirst
  have hlo := word4_first_true e' i hi hfirst'
  have hhi := (word4_bound e' i).2
  have hH : (4:Int)^i=4*(4:Int)^(i-1) := by
    rw [show i=(i-1)+1 by omega,Int.pow_succ]
    have hh : i-1+1-1=i-1 := by omega
    rw [hh,Int.mul_comm]
  have hj : I-i=j := by omega
  refine ⟨i,hi,by omega,?_⟩
  dsimp only
  rw [hB,hj]
  refine ⟨hlo,hhi,by omega,?_⟩
  dsimp [U',V',P',r',y'] at herr
  rw [hji] at herr
  rw [hpow]
  have h18 : (18:Int)*(4:Int)^i*((4:Int)^j*P)=18*((4:Int)^j*(4:Int)^i)*P := by grind +ring
  have h27 : (27:Int)*(4:Int)^i*((4:Int)^j*P)=27*((4:Int)^j*(4:Int)^i)*P := by grind +ring
  rw [←h18,←h27]
  exact herr

#print axioms odd_resonance_band_arith
#print axioms odd_resonance_physical_from
#print axioms odd_resonance_minimal_errors
end BB429.CoarseExit

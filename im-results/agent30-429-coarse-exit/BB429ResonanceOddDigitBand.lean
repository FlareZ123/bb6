import BB429ResonanceOddBand

namespace BB429.CoarseExit
set_option maxHeartbeats 12000000

theorem odd_digit_band_arith
    (T H B y E x z d : Int)
    (hT : 1≤T) (hB : 16≤B) (hHlo : 3*B≤H) (hHhi : H≤4*B)
    (hy : 27≤y) (hE : y≤E)
    (hl : 74*B≤T*(y-27)) (hh : T*E≤84*B)
    (hxlo : (-2*E+6)*B≤x) (hxhi : x≤(-2*y+54)*B)
    (hzlo : y≤z) (hzhi : z≤E)
    (hd : 6*d=2*z-3*x-18) :
    6≤d ∧ 37*H*H≤8*T*d ∧ T*d≤10*H*H := by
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
  have hlow : 74*B*B≤T*d := by grind +ring
  have hH2 : H*H≤16*B*B := by
    have ha := Int.mul_le_mul_of_nonneg_left hHhi hH0
    have hb := Int.mul_le_mul_of_nonneg_right hHhi (show 0≤4*B by omega)
    grind +ring
  have hlow2 : 37*H*H≤8*T*d := by grind +ring
  have hdu : 6*d≤6*E*B+2*E := by rw [hd]; grind +ring
  have hduT := Int.mul_le_mul_of_nonneg_left hdu hT0
  have hhiB := Int.mul_le_mul_of_nonneg_right hh hB0
  have hBsq : 16*B≤B*B := by
    have h := Int.mul_le_mul_of_nonneg_right hB hB0
    exact h
  have hupper : T*d≤90*B*B := by grind +ring
  have hH2' : 9*B*B≤H*H := by
    have ha := Int.mul_le_mul_of_nonneg_right hHlo (show 0≤3*B by omega)
    have hb := Int.mul_le_mul_of_nonneg_left hHlo hH0
    grind +ring
  have hupper2 : T*d≤10*H*H := by grind +ring
  exact ⟨hd0,hlow2,hupper2⟩

/-- The scalar band implies the three exact low-side cycle inequalities.
    All cancellation occurs over integers, before converting to natural
    coordinates. No simulation or enumeration of the resonant word. -/
theorem odd_digit_physical_from
    (hreturn : ∀ j u d : Nat, 6≤d → d%2=0 → (u+1)%4=d%4 →
       4*(d*16^j)+57≤3*u+d+24*j →
       3*u+d+24*j+3≤16*(d*16^j) →
       32*(d*16^j)≤5*(3*u+d+24*j)+75 →
       run (4*j+4) (LowReturnBand.phase u d)=some (0,3*u+d+24*j+39))
    (u w X J : Nat) (T H B y E x z : Int)
    (hX : 16≤X) (hJ : 1≤J) (hT : 1≤T) (hB : 16≤B)
    (hHlo : 3*B≤H) (hHhi : H≤4*B)
    (hy : 27≤y) (hE : y≤E)
    (hl : 74*B≤T*(y-27)) (hh : T*E≤84*B)
    (hxlo : (-2*E+6)*B≤x) (hxhi : x≤(-2*y+54)*B)
    (hzlo : y≤z) (hzhi : z≤E)
    (hU : Uc (u,w)=144*(X:Int)+x)
    (hV : Vc (u,w)=216*(X:Int)+z)
    (hph : phaseOf (u,w)=true) (hu : u%2=1)
    (hscale : (16:Int)^J*H*H=T*(X:Int))
    (hmargin : z+72*(J:Int)≤6*(X:Int)+27) :
    ∃ q, run (4*J+4) (u,w)=some (0,q) := by
  let dI : Int := (w:Int)-(u:Int)-12
  have hd : 6*dI=2*z-3*x-18 := by
    simp [Uc,Vc] at hU hV
    dsimp [dI]
    omega
  obtain ⟨hd6,hlo,hhi⟩ := odd_digit_band_arith T H B y E x z dI hT hB hHlo hHhi hy hE hl hh hxlo hxhi hzlo hzhi hd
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
  have hChi : C≤74*(X:Int)-3 := by omega
  have hP0 : 0≤(16:Int)^J := Int.pow_nonneg (by decide)
  have hlow := Int.mul_le_mul_of_nonneg_right hlo hP0
  have hhigh := Int.mul_le_mul_of_nonneg_right hhi hP0
  have h1 : T*(37*(X:Int))≤T*(8*D) := by dsimp [D]; grind +ring
  have h2 : T*D≤T*(10*(X:Int)) := by dsimp [D]; grind +ring
  have hDlo : 37*(X:Int)≤8*D := Int.le_of_mul_le_mul_left h1 (by omega)
  have hDhi : D≤10*(X:Int) := Int.le_of_mul_le_mul_left h2 (by omega)
  have hDN : (↑(d*16^J):Int)=D := by dsimp [D]; push_cast; rw [hdc]
  have hCN : (↑(3*u+d+24*J):Int)=C := by dsimp [C]; push_cast; rw [hdc]
  have h1N : 4*(d*16^J)+57≤3*u+d+24*J := by
    have h : 4*D+57≤C := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h2N : 3*u+d+24*J+3≤16*(d*16^J) := by
    have h : C+3≤16*D := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h3N : 32*(d*16^J)≤5*(3*u+d+24*J)+75 := by
    have h : 32*D≤5*C+75 := by omega
    rw [←hDN,←hCN] at h
    exact_mod_cast h
  have h := hreturn J u d hd6N he hp h1N h2N h3N
  refine ⟨3*u+d+24*J+39,?_⟩
  simpa [LowReturnBand.phase,hwd] using h


#print axioms BB429.CoarseExit.odd_digit_band_arith
#print axioms BB429.CoarseExit.odd_digit_physical_from
end BB429.CoarseExit

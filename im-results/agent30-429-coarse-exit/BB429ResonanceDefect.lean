import BB429Resonance

namespace BB429.CoarseExit
set_option maxHeartbeats 20000000

/-- Excess above the phase-dependent affine defect baseline. -/
def errorExcess (P r a : Int) (U V : Nat → Int) (e ph : Nat → Bool) (i : Nat) : Int :=
  defect (U i-lead r a e i*P) (V i-r*P)-phaseDefect (ph i)

/-- Only complemented digits create a nonzero additive excess. -/
theorem errorExcess_step (P r a : Int) (U V : Nat → Int) (e ph : Nat → Bool)
    (n i : Nat) (hs : PhaseBlocks U V e ph n) (hi : i<n) :
    errorExcess P r a U V e ph (i+1)=4*errorExcess P r a U V e ph i+
      (if e i then 0 else 6*(V i-r*P+(if ph i then -19 else 1))) := by
  obtain ⟨hp,hu,hv⟩ := hs i hi
  simp only [errorExcess,lead,hu,hv,hp,defect,Int.sub_mul,Int.mul_assoc]
  cases he : e i <;> cases hph : ph i <;> simp [he,hph,phaseDefect] <;> grind +ring

theorem errorExcess_cantor_bounds (P r a x y : Int) (U V : Nat → Int)
    (e ph : Nat → Bool) (n : Nat) (hs : PhaseBlocks U V e ph n)
    (hU : U 0=a*P+x) (hV : V 0=r*P+y) (hstart : ph 0=true)
    (hdef : defect x y=-18) :
    ∀ i, i≤n →
      y+18*(i:Int)≤V i-r*P ∧ V i-r*P≤y+42*(i:Int) ∧
      6*(y-19)*word4 (fun k=> !e k) i≤errorExcess P r a U V e ph i ∧
      errorExcess P r a U V e ph i≤6*(y+42*(i:Int)+1)*word4 (fun k=> !e k) i := by
  intro i hi
  induction i with
  | zero =>
    simp [errorExcess,lead,word4,hU,hV,hstart,phaseDefect,defect] at *
    omega
  | succ i ih =>
    obtain ⟨hyl,hyh,hL,hH⟩ := ih (by omega)
    obtain ⟨hp,hu,hv⟩ := hs i (by omega)
    have hstep := errorExcess_step P r a U V e ph n i hs (by omega)
    let C := word4 (fun k=> !e k) i
    have hC : 0≤C := (word4_bound (fun k=> !e k) i).1
    have hc : word4 (fun k=> !e k) (i+1)=4*C+(if e i then 0 else 1) := by
      rw [word4]
      cases he : e i <;> simp [C,he]
    have hmono := Int.mul_le_mul_of_nonneg_right
      (show 6*(y+42*(i:Int)+1)≤6*(y+42*((i+1:Nat):Int)+1) by omega) hC
    change 6*(y-19)*C≤errorExcess P r a U V e ph i at hL
    change errorExcess P r a U V e ph i≤6*(y+42*(i:Int)+1)*C at hH
    rw [hc,hstep,hv]
    cases he : e i <;> cases hph : ph i <;> simp [he,hph] <;>
      refine ⟨by omega,by omega,?_,?_⟩ <;> grind +ring

/-- Sharp cancellation envelope, in which the old large factor 16^s disappears. -/
theorem first_half_defect_envelope (s j : Nat) (d P : Int)
    (U V : Nat → Int) (e ph : Nat → Bool) (q : State)
    (hres : d=18+216*word4 (fun k=> !e k) (2*s))
    (hz : lead (lowR s) (lowA s d) e (2*s+2)=0)
    (ht : e (2*s)=true) (hf : e (2*s+1)=false)
    (hU : U 0=lowA s d*P+2*d+48*(j:Int))
    (hV : V 0=lowR s*P+3*d+9+72*(j:Int))
    (hs : PhaseBlocks U V e ph (2*s+2)) (hstart : ph 0=true)
    (hphase : ph (2*s)=true)
    (hUq : Uc q=2*U (2*s)-V (2*s)+27)
    (hVq : Vc q=V (2*s)+33) :
    3*d*d-72*d*(s:Int)-10*d+648*(s:Int)+1152≤18*(3*Uc q-4*d*((j:Int)+(s:Int))) ∧
    18*(3*Uc q-4*d*((j:Int)+(s:Int)))≤3*d*d+12*d*(s:Int)+10*d+792 ∧
    72*((j:Int)+(s:Int))+3*d+42-36*(s:Int)≤Vc q-lowR s*P ∧
    Vc q-lowR s*P≤72*((j:Int)+(s:Int))+3*d+42+12*(s:Int) := by
  let x := 2*d+48*(j:Int)
  let y := 3*d+9+72*(j:Int)
  let C := word4 (fun k=> !e k) (2*s)
  let E := errorExcess P (lowR s) (lowA s d) U V e ph (2*s)
  let Y := V (2*s)-lowR s*P
  have hU' : U 0=lowA s d*P+x := by dsimp [x]; omega
  have hV' : V 0=lowR s*P+y := by dsimp [y]; omega
  have hdef : defect x y=-18 := by simp [defect,x,y]; omega
  obtain ⟨hyl,hyh,hEl,hEh⟩ :=
    errorExcess_cantor_bounds P (lowR s) (lowA s d) x y U V e ph (2*s+2)
      hs hU' hV' hstart hdef (2*s) (by omega)
  change _≤Y at hyl
  change Y≤_ at hyh
  change 6*(y-19)*C≤E at hEl
  change E≤6*(y+42*((2*s:Nat):Int)+1)*C at hEh
  have hzmid : 2*lead (lowR s) (lowA s d) e (2*s)=lowR s := by
    rw [show 2*s+2=(2*s+1)+1 by omega,lead,lead,ht,hf] at hz
    simp at hz
    omega
  have hmul := congrArg (fun a : Int => a*P) hzmid
  simp only [Int.mul_assoc] at hmul
  have hEq : 3*Uc q=Y+45+2*E := by
    dsimp [Y,E,errorExcess,defect]
    rw [hphase]
    simp [phaseDefect]
    omega
  have hdC : d=18+216*C := hres
  have hLcalc :
      18*(y+36*(s:Int)+45+12*(y-19)*C-4*d*((j:Int)+(s:Int)))=
        3*d*d-72*d*(s:Int)-10*d+648*(s:Int)+1152 := by
    dsimp [y]
    rw [hdC]
    grind +ring
  have hHcalc :
      18*(y+84*(s:Int)+45+12*(y+84*(s:Int)+1)*C-4*d*((j:Int)+(s:Int)))=
        3*d*d+12*d*(s:Int)+10*d+792 := by
    dsimp [y]
    rw [hdC]
    grind +ring
  push_cast at hyl hyh hEh
  have hL : y+36*(s:Int)+45+12*(y-19)*C≤3*Uc q := by grind +ring
  have hH : 3*Uc q≤y+84*(s:Int)+45+12*(y+84*(s:Int)+1)*C := by grind +ring
  dsimp [y,Y] at hyl hyh
  refine ⟨?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega

/-- Linear-scale threshold for the normalized affine bounds. -/
theorem sharp_envelope_linear (s m d T a Y : Int)
    (hs : 0≤s) (hT : 1≤T) (hdlo : 216*T≤d) (hdhi : d≤936*T)
    (hsT : s≤3*T) (hm : 1024*d≤m)
    (hL : 3*d*d-72*d*s-10*d+648*s+1152≤18*(3*a-4*d*m))
    (hH : 18*(3*a-4*d*m)≤3*d*d+12*d*s+10*d+792)
    (hYl : 72*m+3*d+42-36*s≤Y)
    (hYh : Y≤72*m+3*d+42+12*s) :
    4*d*m-T*m≤3*a ∧ 3*a≤4*d*m+T*m ∧ 72*m≤Y ∧ Y≤73*m := by
  have hd : 216≤d := by omega
  have hds := Int.mul_le_mul_of_nonneg_left (show 4*s+1≤13*T by omega) (show 0≤d by omega)
  have hTm := Int.mul_le_mul_of_nonneg_left (show 13*d≤m by omega) (show 0≤T by omega)
  have hdd := Int.mul_le_mul_of_nonneg_left hdhi (show 0≤d by omega)
  have hTbig := Int.mul_le_mul_of_nonneg_left (show 936*d≤m by omega) (show 0≤T by omega)
  have hds' := Int.mul_le_mul_of_nonneg_left (show s≤d by omega) (show 0≤d by omega)
  have hd2 := Int.mul_le_mul_of_nonneg_left (show 216≤d by omega) (show 0≤d by omega)
  have hL' : -d*(4*s+1)≤3*a-4*d*m := by grind +ring
  have hH' : 3*a-4*d*m≤d*d := by grind +ring
  refine ⟨?_,?_,?_,?_⟩
  · grind +ring
  · grind +ring
  · omega
  · omega

#print axioms BB429.CoarseExit.errorExcess_step
#print axioms BB429.CoarseExit.errorExcess_cantor_bounds
#print axioms BB429.CoarseExit.first_half_defect_envelope
#print axioms BB429.CoarseExit.sharp_envelope_linear
end BB429.CoarseExit

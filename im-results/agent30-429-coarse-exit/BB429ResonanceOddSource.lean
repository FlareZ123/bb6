import BB429ResonanceOddBand

namespace BB429.CoarseExit
set_option maxHeartbeats 12000000

/-- If the initial phase matches even remaining block count, the endpoint
    of the exact ordinary prefix has true phase. -/
theorem phaseBlocks_end_true (U V : Nat → Int) (e ph : Nat → Bool) (n : Nat)
    (hs : PhaseBlocks U V e ph n) (hstart : ph 0=decide (n%2=0)) : ph n=true := by
  have h (i : Nat) (hi : i≤n) : ph i=decide ((n-i)%2=0) := by
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      have hstep := (hs i (by omega)).1
      rw [hstep,ih (by omega)]
      by_cases he : (n-i)%2=0
      · have hodd : (n-(i+1))%2=1 := by omega
        simp [he,hodd]
      · have heven : (n-(i+1))%2=0 := by omega
        simp [he,heven]
  simpa using h n (by omega)

/-- Scalar input region sufficient for all possible minimal resonance lengths.
    It depends only on the two initial burst errors, not on a branch word. -/
def OddBandData (m h I : Nat) (a y : Int) : Prop :=
  ∀ i : Nat, 1≤i → i≤I → (4:Int)^(i-1)≤(a-18)/54 → 3*((a-18)/54)+1≤(4:Int)^i →
    let B := (a-18)/54
    let Y := y+18*((I-i:Nat):Int)
    let E := Y+42*(i:Int)
    4≤B ∧ i<m+h ∧ 37*B≤2*(16:Int)^h*(Y-27) ∧
      (16:Int)^h*E≤22*B ∧ E+72*((m+h-i:Nat):Int)≤6*(16:Int)^m+36

/-- The ordinary second burst is closed even when its Cantor resonance is
    present, provided the scalar band holds. -/
theorem return_from_exact_burst_odd_band
    (p : State) (I m h : Nat) (a P y : Int)
    (hodd : p.2%2=1) (hy : 27≤y)
    (hU : Uc p=a*P) (hV : Vc p=(27*(4:Int)^I)*P+y)
    (hsep : 3*cap (budget 0 y (I+4)) (I+4)+39<P)
    (ha : 18<a) (hamod : a%24=0)
    (hph : phaseOf p=decide (I%2=0))
    (hscale : (4:Int)^I*P=8*(16:Int)^m)
    (hband : OddBandData m h I a y) :
    ∃ k t, 0<k ∧ k≤2*I+4*(m+h)+8 ∧ run k p=some t ∧ isSection t := by
  classical
  let L := I+4
  let r : Int := 27*(4:Int)^I
  by_cases hex : ∃ k t, 0<k ∧ k≤2*L ∧ run k p=some t ∧ isSection t
  · obtain ⟨k,t,hk,hkn,hrun,hs⟩ := hex
    exact ⟨k,t,hk,by dsimp [L] at hkn; omega,hrun,hs⟩
  · have hg : good p (2*L) := by
      rcases negative_prefix_or_return p P r a y L hodd hy hU (by simpa [r] using hV) hsep with hh|hh
      · exact False.elim (hex hh)
      · exact hh
    have hav : avoid p (2*L) := by
      intro k hk hkN hs
      exact hex ⟨k,trace p k,hk,hkN,hg k hkN,hs⟩
    obtain ⟨hpar,e,hb⟩ := tracePhasePrefix p L (2*L) hodd hg hav (by omega)
    let U := fun i => Uc (trace p (2*i))
    let V := fun i => Vc (trace p (2*i))
    let ph := fun i => phaseOf (trace p (2*i))
    have hU' : U 0=a*P := by simpa [U,trace,run] using hU
    have hV' : V 0=r*P+y := by simpa [V,trace,run,r] using hV
    have hphys : Physical U V L := by intro i hi; simp [U,V,Uc,Vc]; omega
    have hB := leading_bounds P r a 0 y L L U V e (by decide) (by omega) (by omega) (by simpa using hU') hV'
      (phase_blocks_weaken U V e ph L hb) hphys hsep
    have hH : 0<(4:Int)^I := Int.pow_pos (by decide)
    have hZ : lead r a e I=(4:Int)^I*(a-54*word4 e I) := by rw [lead_word4]; dsimp [r]; grind +ring
    have hforced := four_scaled ((4:Int)^I) r a e I (a-54*word4 e I) hH rfl hZ (by simpa [L] using hB)
    have hres : a=18+54*word4 e I := by
      rcases hforced with hz|hr
      · rw [hz,Int.mul_zero] at hZ
        have he := negative_error P r a y L U V e ph hy hU' hV' hb I (by dsimp [L]; omega)
        have hp := hphys I (by dsimp [L]; omega)
        rw [hZ,Int.zero_mul,Int.sub_zero] at he
        omega
      · omega
    have hpos : 0<word4 e I := by omega
    have hI : 1≤I := by cases I with | zero => simp [word4] at hpos | succ i => omega
    have hlast : e (I-1)=true := by
      have hw : word4 e I=4*word4 e (I-1)+(if e (I-1) then 1 else 0) := by
        calc
          word4 e I = word4 e ((I-1)+1) := by congr; omega
          _ = _ := by rw [word4]
      cases he : e (I-1) <;> simp [he] at hw ⊢ <;> omega
    have hphI : ph I=true := by
      apply phaseBlocks_end_true U V e ph I
      · intro j hj; exact hb j (by dsimp [L]; omega)
      · simpa [ph,trace,run] using hph
    have hphPrev : ph (I-1)=false := by
      have hh := (hb (I-1) (by dsimp [L]; omega)).1
      change ph (I-1+1)= !ph (I-1) at hh
      rw [show I-1+1=I by omega,hphI] at hh
      cases h : ph (I-1) <;> simp [h] at hh ⊢
    have hUmod : U I%12=0 := by
      have hu := (hb (I-1) (by dsimp [L]; omega)).2.1
      change U (I-1+1)=4*U (I-1)-(if e (I-1) then 2*V (I-1) else 0)+(if e (I-1) then if ph (I-1) then 54 else 6 else 0) at hu
      rw [show I-1+1=I by omega,hlast,hphPrev] at hu
      simp at hu
      have hVmod : V (I-1)%12=9 := by
        have hp : phaseOf (trace p (2*(I-1)))=false := hphPrev
        have ho : (trace p (2*(I-1))).2%2=1 := hpar (I-1) (by dsimp [L]; omega)
        simp [phaseOf] at hp
        dsimp [V]
        simp [Vc]
        omega
      have hU6 : U (I-1)%6=0 := by simp [U,Uc]
      omega
    obtain ⟨i,hi,hiI,hlo,hhi,hHhi,hzlo,hzhi,hxlo,hxhi⟩ :=
      odd_resonance_minimal_errors I L P a y U V e ph (by dsimp [L]; omega) ha hres hU' (by simpa [r] using hV') hb
    let B := (a-18)/54
    let Y := y+18*((I-i:Nat):Int)
    let E := Y+42*(i:Int)
    let J := m+h-i
    let q := trace p (2*I)
    let x := U I-(18*(4:Int)^I)*P
    let z := V I-(27*(4:Int)^I)*P
    obtain ⟨hB4,hiM,hl,hh,hmargin⟩ := hband i hi hiI hlo hhi
    have hscaleU : Uc q=144*((16^m:Nat):Int)+x := by
      dsimp [q,x,U]; push_cast; grind +ring
    have hscaleV : Vc q=216*((16^m:Nat):Int)+z := by
      dsimp [q,z,V]; push_cast; grind +ring
    have hscaleJ : (16:Int)^J*(4:Int)^i*(4:Int)^i=(16:Int)^h*((16^m:Nat):Int) := by
      have hh : (4:Int)^i*(4:Int)^i=16^i := by rw [←Int.mul_pow]; rfl
      rw [Int.mul_assoc,hh,←Int.pow_add]
      have he : J+i=h+m := by dsimp [J]; omega
      rw [he,Int.pow_add]
      push_cast
      rfl
    have huodd : q.1%2=1 := by
      change Uc q%12=0 at hUmod
      simp [Uc] at hUmod
      omega
    obtain ⟨z',hret⟩ := odd_resonance_physical_from LowReturnBand.return_test q.1 q.2 (16^m) J ((16:Int)^h) ((4:Int)^i) B Y E x z
      (Nat.pow_pos (by decide)) (by dsimp [J]; omega)
      (Int.pow_pos (by decide)) hB4 (by dsimp [B]; omega) hHhi
      (by dsimp [Y]; omega) (by dsimp [E]; omega) hl hh hxlo hxhi
      (by dsimp [z,Y] at *; omega) hzhi
      (by simpa only [Prod.eta] using hscaleU) (by simpa only [Prod.eta] using hscaleV)
      (by simpa only [Prod.eta] using hphI) huodd hscaleJ
      (by dsimp [J,E,Y,z] at *; omega)
    refine ⟨2*I+(4*J+6),(11,z'),by omega,by dsimp [J]; omega,?_,by simp [isSection]⟩
    rw [run_add,hg (2*I) (by dsimp [L]; omega),Option.bind_some]
    simpa [q] using hret

#print axioms phaseBlocks_end_true
#print axioms return_from_exact_burst_odd_band

end BB429.CoarseExit

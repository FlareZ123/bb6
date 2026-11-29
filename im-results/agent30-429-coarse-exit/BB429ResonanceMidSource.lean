import BB429ResonanceMidEnvelope
import BB429ResonanceParityLarge

namespace BB429.CoarseExit
set_option maxHeartbeats 10000000

private theorem mid_pow16_ge (s : Nat) : (s:Int)+1≤(16:Int)^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [Int.pow_succ,Int.natCast_succ]; omega

/-- Uniform conversion of the exact midpoint envelope to the broad affine
    bounds used by the true-phase second-resonance evacuation. -/
theorem first_half_envelope_to_affine
    (s j : Nat) (d B a Y : Int)
    (hd : 6≤d) (hB : 0≤B) (hBhi : 3*B+1≤(16:Int)^s)
    (hsmall : 36*(s:Int)≤3*d+42)
    (hm : 4096*(d+(s:Int)+1)*(16:Int)^s≤(j:Int)+(s:Int))
    (hL : 12*d*(16:Int)^s-(36*d+72+1008*(s:Int))*B-9*d+54-252*(s:Int)≤3*a-4*d*(j:Int))
    (hH : 3*a-4*d*(j:Int)≤12*d*(16:Int)^s-(36*d-216)*B-9*d+54-108*(s:Int))
    (hYl : 72*(j:Int)+3*d+42+36*(s:Int)≤Y)
    (hYh : Y≤72*(j:Int)+3*d+42+84*(s:Int)) :
    4*d*((j:Int)+(s:Int))-((j:Int)+(s:Int))≤3*a ∧
    3*a≤4*d*((j:Int)+(s:Int))+((j:Int)+(s:Int)) ∧
    72*((j:Int)+(s:Int))≤Y ∧ Y≤73*((j:Int)+(s:Int)) := by
  let F : Int := (16:Int)^s
  have hF : 1≤F := by dsimp [F]; have h := Int.pow_pos (m:=s) (show (0:Int)<16 by decide); omega
  have hsF : (s:Int)≤F := by
    have h := mid_pow16_ge s
    dsimp [F]; omega
  have hBF : B≤F := by dsimp [F]; omega
  have hCF := Int.mul_le_mul_of_nonneg_left hBF (show 0≤36*d+72+1008*(s:Int) by omega)
  have hCF' := Int.mul_nonneg (show 0≤36*d-216 by omega) hB
  have hds := Int.mul_le_mul_of_nonneg_left hsF (show 0≤4*d by omega)
  have hds0 := Int.mul_nonneg (show 0≤4*d by omega) (show 0≤(s:Int) by omega)
  have htail := Int.mul_le_mul_of_nonneg_left hF (show 0≤9*d+252*(s:Int) by omega)
  have htail2 := Int.mul_le_mul_of_nonneg_left hF (show 0≤3*d+42+12*(s:Int) by omega)
  have hpositive := Int.mul_nonneg (show 0≤12*d by omega) (show 0≤F by omega)
  have hM := Int.mul_nonneg (show 0≤4096*(d+(s:Int)+1)-(49*d+72+1260*(s:Int)) by omega) (show 0≤F by omega)
  have hM2 := Int.mul_nonneg (show 0≤4096*(d+(s:Int)+1)-(12*d+54) by omega) (show 0≤F by omega)
  have hM3 := Int.mul_nonneg (show 0≤4096*(d+(s:Int)+1)-(3*d+42+12*(s:Int)) by omega) (show 0≤F by omega)
  change 4096*(d+(s:Int)+1)*F≤(j:Int)+(s:Int) at hm
  change 12*d*F-(36*d+72+1008*(s:Int))*B-9*d+54-252*(s:Int)≤3*a-4*d*(j:Int) at hL
  change 3*a-4*d*(j:Int)≤12*d*F-(36*d-216)*B-9*d+54-108*(s:Int) at hH
  have h54 := Int.mul_le_mul_of_nonneg_left hF (show (0:Int)≤54 by decide)
  have hdist : 4*d*((j:Int)+(s:Int))=4*d*(j:Int)+4*d*(s:Int) := by grind +ring
  rw [hdist]
  have hL' : -(4096*(d+(s:Int)+1)*F)≤3*a-4*d*(j:Int)-4*d*(s:Int) := by grind +ring
  have hH' : 3*a-4*d*(j:Int)-4*d*(s:Int)≤4096*(d+(s:Int)+1)*F := by grind +ring
  have hY : 3*d+42+12*(s:Int)≤4096*(d+(s:Int)+1)*F := by grind +ring
  omega
end BB429.CoarseExit

namespace BB429.CoarseExit
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

/-- For deviations in the first zero-resonance residue, every sufficiently
    separated prepared excursion either returns early or reaches its exact
    first half-cancellation with controlled affine errors. -/
theorem prepared_resonant_midpoint
    (s j d u : Nat) (hd : 6≤d) (hp : d%4=2) (hd27 : d%27=18)
    (hsmall : 36*s≤3*d+42)
    (hm : 4096*(d+s+1)*16^s≤j+s)
    (hc : 3*(24*16^(j+s)-3)+d+24*j=3*u+d*16^j)
    (hg : 5*(d*16^j)+7≤u)
    (hsep : 3*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+39<(16:Int)^j) :
    (∃ k t, 0<k ∧ k≤8*(j+s)+15 ∧ run k (prepared (j+s) d)=some t ∧ isSection t) ∨
    (∃ q, run (8*(j+s)+4) (prepared (j+s) d)=some q ∧ q.2%2=0 ∧
      (Uc q%24=0 ∨ Uc q%24=12) ∧ Vc q%12=0 ∧
      4*(d:Int)*((j:Int)+(s:Int))-((j:Int)+(s:Int))≤3*Uc q ∧
      3*Uc q≤4*(d:Int)*((j:Int)+(s:Int))+((j:Int)+(s:Int)) ∧
      72*((j:Int)+(s:Int))≤Vc q-216*(16:Int)^(j+s) ∧
      Vc q-216*(16:Int)^(j+s)≤73*((j:Int)+(s:Int)) ∧
      Uc q≤2*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+27 ∧
      Vc q-216*(16:Int)^(j+s)≤lowY d j+84*(s:Int)+33) := by
  classical
  obtain ⟨hr,ho,hu,hv⟩ := prepared_phase s j d u hd hp hc hg
  let p := LowReturnBand.phase u (d*16^j)
  let P : Int := (16:Int)^j
  let x := lowX d j
  let y := lowY d j
  let L := lowL s
  let N := 2*L
  have hj : 2≤j := by
    have hP : 1≤16^s := Nat.pow_pos (by decide)
    have h := Nat.le_mul_of_pos_right (4096*(d+s+1)) (by omega : 0<16^s)
    omega
  have hph : phaseOf p=true := by
    simp [p,phaseOf,LowReturnBand.phase]
    have hX : 1≤16^(j+s) := Nat.pow_pos (by decide)
    omega
  have hx : 0≤x := by simp [x,lowX]; omega
  have hy : 153<y := by
    have hh := Nat.le_mul_of_pos_right (4096*(d+s+1)) (Nat.pow_pos (a:=16) (n:=s) (by decide))
    simp [y,lowY]
    omega
  have hdef : defect x y=-18 := by simp [defect,x,y,lowX,lowY]; omega
  by_cases hex : ∃ k t, 0<k ∧ k≤N ∧ run k p=some t ∧ isSection t
  · obtain ⟨k,t,hk,hkn,ht,hs⟩ := hex
    left
    refine ⟨4*(j+s)+3+4*j+k,t,by omega,by dsimp [N,L,lowL] at hkn; omega,?_,hs⟩
    rw [run_add,hr,Option.bind_some,ht]
  · have hgood : good p N := by
      rcases positive_prefix_or_return p P (lowR s) (lowA s d) x y L ho hx hy hu hv hph hdef hsep with h|h
      · exact False.elim (hex h)
      · exact h
    have hav : avoid p N := by
      intro k hk hkN hs
      exact hex ⟨k,trace p k,hk,hkN,hgood k hkN,hs⟩
    obtain ⟨hpar,e,hb⟩ := tracePhasePrefix p L N ho hgood hav (by omega)
    let U := fun i => Uc (trace p (2*i))
    let V := fun i => Vc (trace p (2*i))
    let ph := fun i => phaseOf (trace p (2*i))
    have hU0 : U 0=lowA s d*P+x := by simpa [U,trace,run] using hu
    have hV0 : V 0=lowR s*P+y := by simpa [V,trace,run] using hv
    have hph0 : ph 0=true := by simpa [ph,trace,run] using hph
    have hphys : Physical U V L := by intro i hi; simp [U,V,Uc,Vc]; omega
    have hweak := phase_blocks_weaken U V e ph L hb
    have hmid := lead_middle s d P x y U V e hx (by omega) hU0 hV0 hweak hphys hsep
    have hz : lead (lowR s) (lowA s d) e (2*s+2)=0 := by
      rcases hmid with h|h
      · exact h.1
      · omega
    obtain ⟨ht,hf,hres⟩ := lead_zero_resonance s d e (by omega) hz
    have hp8 : d%8=2 := by omega
    have hDeven : (d*16^j)%2=0 := by rw [Nat.mul_mod,show d%2=0 by omega]; simp
    have huodd : u%2=1 := by simp [LowReturnBand.phase] at ho; omega
    have hu0 : U 0%12=0 := by
      have hh : Uc p%12=0 := by simp [Uc,p,LowReturnBand.phase]; omega
      simpa [U,trace,run] using hh
    have hv0 : V 0%24=15 := by
      rw [hV0]
      simp [lowR,y,lowY,P]
      have h : (216:Int)*16^s*16^j=216*(16^s*16^j) := by grind +ring
      rw [h]
      omega
    obtain ⟨hphase,hUmod,hVmod⟩ := phaseBlocks_paired_residue U V e ph L hb hph0 hu0 hv0 s (by dsimp [L,lowL]; omega)
    have hVstep : V (2*s+1)=V (2*s)+42 := by
      have h := (hb (2*s) (by dsimp [L,lowL]; omega)).2.2
      change V (2*s+1)=V (2*s)+(if e (2*s) then if ph (2*s) then 42 else 30 else 18) at h
      rw [ht,hphase] at h
      exact h
    let q := trace p (4*s+1)
    have hstep1 : next (trace p (2*(2*s)))=some q := by
      have h := good_step p N (2*(2*s)) hgood (by dsimp [N,L,lowL]; omega)
      simpa [q,show 2*(2*s)+1=4*s+1 by omega] using h
    have hstep2 : next q=some (trace p (2*(2*s+1))) := by
      have h := good_step p N (4*s+1) hgood (by dsimp [N,L,lowL]; omega)
      simpa [q,show 4*s+1+1=2*(2*s+1) by omega] using h
    obtain ⟨he,hUq,hVq⟩ := resonance_half_cancel (trace p (2*(2*s))) q (trace p (2*(2*s+1)))
      (hpar (2*s) (by dsimp [L,lowL]; omega)) hphase hstep1 hstep2
      (by dsimp [q]; exact hav _ (by omega) (by dsimp [N,L,lowL]; omega))
      (hav _ (by omega) (by dsimp [N,L,lowL]; omega)) hVstep
    have hUq' : Uc q=2*U (2*s)-V (2*s)+27 := hUq
    have hVq' : Vc q=V (2*s)+33 := hVq
    have hUqmod : Uc q%24=0 ∨ Uc q%24=12 := by omega
    have hVqmod : Vc q%12=0 := by omega
    have hUform : U 0=lowA s d*P+2*(d:Int)+48*(j:Int) := by rw [hU0]; simp [x,lowX]; omega
    have hVform : V 0=lowR s*P+3*(d:Int)+9+72*(j:Int) := by rw [hV0]; simp [y,lowY]; omega
    have henv := first_half_affine_envelope s j d P U V e ph q hres hz ht hf hUform hVform
      (fun i hi => hb i (by dsimp [L,lowL]; omega)) hUq' hVq'
    have hB := word4_bound e (2*s)
    have hpow : (4:Int)^(2*s)=(16:Int)^s := by rw [Int.pow_mul]; rfl
    rw [hpow] at hB
    have hmI : (4096:Int)*(d+s+1)*(16:Int)^s≤(j:Int)+(s:Int) := by exact_mod_cast hm
    have hsmallI : 36*(s:Int)≤3*(d:Int)+42 := by exact_mod_cast hsmall
    obtain ⟨hlo,hhi,hYlo,hYhi⟩ := first_half_envelope_to_affine s j d (word4 e (2*s)) (Uc q) (Vc q-lowR s*P)
      (by omega) hB.1 hB.2 hsmallI hmI henv.1 henv.2.1 henv.2.2.1 henv.2.2.2
    have hRP : lowR s*P=216*(16:Int)^(j+s) := by
      dsimp [lowR,P]
      rw [Int.pow_add]
      grind +ring
    rw [hRP] at hYlo hYhi
    have herr := errors P (lowR s) (lowA s d) x y L L U V e hx (by omega) (by omega) hU0 hV0 hweak (2*s) (by dsimp [L,lowL]; omega)
    have hBnon : 0≤budget x y L := by simp [budget]; omega
    have hM := cap_mono _ hBnon (2*s) L (by dsimp [L,lowL]; omega)
    have hzmid : 2*lead (lowR s) (lowA s d) e (2*s)=lowR s := by
      rw [show 2*s+2=(2*s+1)+1 by omega,lead,lead,ht,hf] at hz
      simp at hz
      omega
    have hmul := congrArg (fun a : Int => a*P) hzmid
    simp only [Int.mul_assoc] at hmul
    have hUb : Uc q≤2*cap (budget x y L) L+27 := by omega
    have hVb : Vc q-216*(16:Int)^(j+s)≤y+84*(s:Int)+33 := by
      rw [←hRP]
      have h := henv.2.2.2
      dsimp [y,lowY]
      omega
    right
    refine ⟨q,?_,he,hUqmod,hVqmod,hlo,hhi,hYlo,hYhi,hUb,hVb⟩
    rw [show 8*(j+s)+4=(4*(j+s)+3+4*j)+(4*s+1) by omega,run_add,hr,Option.bind_some]
    exact hgood _ (by dsimp [N,L,lowL]; omega)
end BB429.CoarseExit

#print axioms BB429.CoarseExit.first_half_envelope_to_affine
#print axioms BB429.CoarseExit.prepared_resonant_midpoint

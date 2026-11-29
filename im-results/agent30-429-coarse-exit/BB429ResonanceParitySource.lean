import BB429ResonanceParity

namespace BB429.CoarseExit

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

/-- In the even low-digit-parity resonance sector, the first separated
    excursion either returns safely or reaches a small even-counter state
    with exact rank bounds and U congruent to 12 modulo 24. This includes all
    mixed ordinary words, not just fixed small Cantor deviations. -/
theorem return_or_small_half
    (p : State) (s : Nat) (d P x y : Int)
    (hodd : p.2%2=1) (hph : phaseOf p=true) (hr : 360≤Vc p)
    (hd : 0<d) (hd4 : d%4=2) (hx : 0≤x) (hy : 153<y)
    (hdef : defect x y=-18) (hu0 : Uc p%12=0) (hv0 : Vc p%24=15)
    (hpar : lowDigitSum ((d-18)/216) s%2=0)
    (hU : Uc p=lowA s d*P+x) (hV : Vc p=lowR s*P+y)
    (hsep : 3*cap (budget x y (lowL s)) (lowL s)+39<P)
    (n : Nat) (hbound : (4:Int)^n>lowR s*P+y+42*(lowL s+n)+72) :
    (∃ k t, 0<k ∧ k≤2*(lowL s+n) ∧ run k p=some t ∧ isSection t) ∨
    (∃ q, run (4*s+1) p=some q ∧ q.2%2=0 ∧ Uc q%24=12 ∧
      Uc q≤2*cap (budget x y (lowL s)) (lowL s)+27 ∧
      33≤Vc q-lowR s*P ∧ Vc q-lowR s*P≤y+84*s+33) := by
  classical
  by_cases hex : ∃ k t, 0<k ∧ k≤2*lowL s ∧ run k p=some t ∧ isSection t
  · obtain ⟨k,t,hk,hkn,hrun,hs⟩ := hex
    exact Or.inl ⟨k,t,hk,by omega,hrun,hs⟩
  · let N := 2*lowL s
    have hg : good p N := by
      rcases positive_prefix_or_return p P (lowR s) (lowA s d) x y (lowL s) hodd hx hy hU hV hph hdef hsep with h|h
      · exact False.elim (hex h)
      · exact h
    have hav : avoid p N := by
      intro k hk hkN hs
      exact hex ⟨k,trace p k,hk,hkN,hg k hkN,hs⟩
    obtain ⟨ho,e,hb⟩ := tracePhasePrefix p (lowL s) N hodd hg hav (by omega)
    let U := fun i => Uc (trace p (2*i))
    let V := fun i => Vc (trace p (2*i))
    let ph := fun i => phaseOf (trace p (2*i))
    let i := 2*s+2
    have hU' : U 0=lowA s d*P+x := by simpa [U,trace,run] using hU
    have hV' : V 0=lowR s*P+y := by simpa [V,trace,run] using hV
    have hph' : ph 0=true := by simpa [ph,trace,run] using hph
    have hu0' : U 0%12=0 := by simpa [U,trace,run] using hu0
    have hv0' : V 0%24=15 := by simpa [V,trace,run] using hv0
    have hphys : Physical U V (lowL s) := by intro j hj; simp [U,V,Uc,Vc]; omega
    have hweak := phase_blocks_weaken U V e ph _ hb
    have hmid := lead_middle s d P x y U V e hx (by omega) hU' hV' hweak hphys hsep
    rcases hmid with ⟨hz,_⟩|⟨hlead,_⟩
    · right
      obtain ⟨ht,hf,hdres⟩ := lead_zero_resonance s d e hd4 hz
      have hdword : (d-18)/216=word4 (fun k => !e k) (2*s) := by omega
      have hcount := falseOddCount_word e s
      have hcountEven : falseOddCount e s%2=0 := by rw [hcount,←hdword]; exact hpar
      obtain ⟨hphase,hUmod,hVmod⟩ := phaseBlocks_paired_residue U V e ph (lowL s) hb hph' hu0' hv0' s (by simp [lowL])
      have hVmod' : V (2*s)%24=15 := by omega
      have hVstep : V (2*s+1)=V (2*s)+42 := by
        have h := (hb (2*s) (by simp [lowL])).2.2
        change V (2*s+1)=V (2*s)+(if e (2*s) then if ph (2*s) then 42 else 30 else 18) at h
        rw [ht,hphase] at h
        exact h
      let q := trace p (4*s+1)
      have hstep1 : next (trace p (2*(2*s)))=some q := by
        have h := good_step p N (2*(2*s)) hg (by dsimp [N,lowL]; omega)
        simpa [q,show 2*(2*s)+1=4*s+1 by omega] using h
      have hstep2 : next q=some (trace p (2*(2*s+1))) := by
        have h := good_step p N (4*s+1) hg (by dsimp [N,lowL]; omega)
        simpa [q,show 4*s+1+1=2*(2*s+1) by omega] using h
      obtain ⟨he,hUq,hVq⟩ := resonance_half_cancel (trace p (2*(2*s))) q (trace p (2*(2*s+1)))
        (ho (2*s) (by simp [lowL])) hphase hstep1 hstep2
        (by dsimp [q]; exact hav _ (by omega) (by dsimp [N,lowL]; omega))
        (hav _ (by omega) (by dsimp [N,lowL]; omega)) hVstep
      have herr := errors P (lowR s) (lowA s d) x y (lowL s) (lowL s) U V e hx (by omega) (by omega) hU' hV' hweak (2*s) (by simp [lowL])
      have hB : 0≤budget x y (lowL s) := by simp [budget]; omega
      have hM := cap_mono _ hB (2*s) (lowL s) (by simp [lowL])
      have hdata := half_cancel_error (lowR s) P (lowA s d) y (2*s) e U V q
        (cap (budget x y (lowL s)) (lowL s)) hz ht hf
        (by omega) herr.2.2
        hUq hVq hUmod hVmod'
      refine ⟨q,hg _ (by dsimp [N,lowL]; omega),he,hdata.1,hdata.2.1,hdata.2.2.1,?_⟩
      have h := hdata.2.2.2
      push_cast at h
      omega
    · left
      change 3*lead (lowR s) (lowA s d) e i=2*lowR s at hlead
      have hseen : ∃ j, j<i ∧ e j=false := by
        by_cases h : ∃ j, j<i ∧ e j=false
        · exact h
        · exfalso
          have hall : ∀ j, j<i → e j=true := by
            intro j hj
            cases he : e j
            · exact False.elim (h ⟨j,hj,he⟩)
            · rfl
          have ha : 3*lowA s d<2*lowR s := by simp [lowA,lowR]; omega
          have hh := lead_all_true_below (lowR s) (lowA s d) e i ha hall
          omega
      have he := error_strict_after_F P (lowR s) (lowA s d) x y (lowL s) U V e ph (by omega) hU' hV' hph' hdef hb i (by dsimp [i,lowL]; omega) hseen
      have hmul := congrArg (fun q : Int => q*P) hlead
      simp only [Int.mul_assoc] at hmul
      have hgap : 0<corridorGap (trace p (2*i)) := by
        unfold defect at he
        change phaseDefect (ph i)<3*(U i-lead (lowR s) (lowA s d) e i*P)-2*(V i-lowR s*P) at he
        unfold corridorGap defect
        change 0<3*U i-2*V i-phaseDefect (ph i)
        omega
      have hv := error_corridor P (lowR s) (lowA s d) x y (lowL s) U V e ph (by omega) hU' hV' hph' hdef hb i (by dsimp [i,lowL]; omega)
      have hr' : 360≤Vc (trace p (2*i)) := by change 360≤V i; omega
      have hoi := ho i (by dsimp [i,lowL]; omega)
      have herr := errors P (lowR s) (lowA s d) x y (lowL s) (lowL s) U V e hx (by omega) (by omega) hU' hV' hweak i (by dsimp [i,lowL]; omega)
      have hm : (4:Int)^n≤4^n*corridorGap (trace p (2*i)) := by
        have hh := Int.mul_le_mul_of_nonneg_left (show 1≤corridorGap (trace p (2*i)) by omega) (show 0≤(4:Int)^n from Int.pow_nonneg (by decide))
        simpa using hh
      have hbig : (4:Int)^n*corridorGap (trace p (2*i))>Vc (trace p (2*i))+42*n+72 := by
        change (4:Int)^n*corridorGap (trace p (2*i))>V i+42*n+72
        have hi : i≤lowL s := by dsimp [i,lowL]; omega
        push_cast at hbound
        omega
      obtain ⟨k,t,hk,hkn,hrun,hs⟩ := above_return (trace p (2*i)) hoi hr' hgap n hbig
      refine ⟨2*i+k,t,by omega,by dsimp [i,lowL]; omega,?_,hs⟩
      rw [run_add,hg (2*i) (by dsimp [N,i,lowL]; omega),Option.bind_some,hrun]

/-- A single source-level return theorem covering the even low-digit parity
    sector of the entire first resonance family. The two quantitative
    separation hypotheses are explicit and independent of branch words. -/
theorem prepared_parity_return (s j d u s2 j2 : Nat) (hd : 6≤d) (hp : d%8=2)
    (hpar : lowDigitSum (((d:Int)-18)/216) s%2=0)
    (hj : 2≤j) (hdsmall : d≤16^s)
    (hm : j2+s2=j+s)
    (hc : 3*(24*16^(j+s)-3)+d+24*j=3*u+d*16^j)
    (hg : 5*(d*16^j)+7≤u)
    (hsep : 3*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+39<(16:Int)^j)
    (hU2 : 2*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+27≤108*(16:Int)^s2)
    (hsep2 : 3*cap (budget 0 (lowY d j+84*(s:Int)+33+9*((4*j2+1:Nat):Int)) (2*s2+5)) (2*s2+5)+39<(2:Int)^(4*j2+1)) :
    ∃ k t, 0<k ∧ k≤12*(j+s)+31 ∧ run k (prepared (j+s) d)=some t ∧ isSection t := by
  obtain ⟨hr,ho,hu,hv⟩ := prepared_phase s j d u hd (by omega) hc hg
  let p := LowReturnBand.phase u (d*16^j)
  have hph : phaseOf p=true := by
    simp [p,phaseOf,LowReturnBand.phase]
    have hX : 1≤16^(j+s) := Nat.pow_pos (by decide)
    omega
  have hD : d≤d*16^j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hRank : 360≤Vc p := by
    have hW : 55≤u+12+d*16^j := by omega
    have hU : 37≤u := by omega
    change 360≤6*(u:Int)+3*((u+12+d*16^j:Nat):Int)
    omega
  have hDeven : (d*16^j)%2=0 := by
    rw [Nat.mul_mod]
    rw [show d%2=0 by omega]
    simp
  have huodd : u%2=1 := by
    simp [LowReturnBand.phase] at ho
    omega
  have hu0 : Uc p%12=0 := by simp [Uc,p,LowReturnBand.phase]; omega
  have hv0 : Vc p%24=15 := by
    change Vc p=lowR s*(16:Int)^j+lowY d j at hv
    rw [hv]
    simp [lowR,lowY]
    have h : (216:Int)*16^s*16^j=216*(16^s*16^j) := by grind +ring
    rw [h]
    omega
  have hx : 0≤lowX d j := by simp [lowX]; omega
  have hy : 153<lowY d j := by simp [lowY]; omega
  have hdef : defect (lowX d j) (lowY d j)=-18 := by simp [defect,lowX,lowY]; omega
  let n := 2*(j+s)+8
  have hX : (16:Int)^(j+s)=(16:Int)^j*(16:Int)^s := Int.pow_add _ _ _
  have hPow : (4:Int)^n=65536*(16:Int)^(j+s) := by
    dsimp [n]
    rw [Int.pow_add,Int.pow_mul]
    change (16:Int)^(j+s)*65536=65536*(16:Int)^(j+s)
    exact Int.mul_comm _ _
  have hScale : (16:Int)*(↑j+↑s)≤(16:Int)^(j+s) := by
    have h := scale_ge (j+s)
    exact_mod_cast h
  have hD' : (d:Int)≤(16:Int)^(j+s) := by
    have hh : (16:Int)^s≤(16:Int)^j*(16:Int)^s := by
      have hjp : (1:Int)≤(16:Int)^j := by have hh := Int.pow_pos (m:=j) (show (0:Int)<16 by decide); omega
      have hh := Int.mul_le_mul_of_nonneg_right hjp (show 0≤(16:Int)^s from Int.pow_nonneg (by decide))
      simpa using hh
    have hd' : (d:Int)≤(16:Int)^s := by exact_mod_cast hdsmall
    omega
  have hOne : (1:Int)≤(16:Int)^(j+s) := by have h := Int.pow_pos (m:=j+s) (show (0:Int)<16 by decide); omega
  have hRP : lowR s*(16:Int)^j=216*(16:Int)^(j+s) := by
    unfold lowR
    rw [hX]
    grind +ring
  have hbound : (4:Int)^n>lowR s*(16:Int)^j+lowY d j+42*(lowL s+n)+72 := by
    rw [hPow,hRP]
    simp [lowY,lowL,n]
    omega
  have hh := return_or_small_half
    p s d ((16:Int)^j) (lowX d j) (lowY d j) ho hph hRank (by omega) (by omega) hx hy hdef hu0 hv0 hpar hu hv hsep n hbound
  rcases hh with ⟨k,t,hk,hkn,ht,hs⟩|⟨q,hq,hqe,hqm,hqu,hqlo,hqhi⟩
  · refine ⟨4*(j+s)+3+4*j+k,t,by omega,by dsimp [lowL,n] at hkn; omega,?_,hs⟩
    rw [run_add,hr,Option.bind_some,ht]
  · have hV2 : 33≤Vc q-216*(16:Int)^(j2+s2) ∧ Vc q-216*(16:Int)^(j2+s2)≤lowY d j+84*(s:Int)+33 := by
      rw [hm,←hRP]
      exact ⟨hqlo,hqhi⟩
    obtain ⟨k,t,hk,hkn,ht,hs⟩ := small_even_return_from return_from_exact_burst q s2 j2 (lowY d j+84*(s:Int)+33)
      hqe hqm (by omega) hV2 hsep2
    refine ⟨4*(j+s)+3+4*j+(4*s+1)+k,t,by omega,by omega,?_,hs⟩
    rw [run_add,run_add,hr,Option.bind_some,hq,Option.bind_some,ht]

#print axioms return_or_small_half
#print axioms prepared_parity_return

end BB429.CoarseExit

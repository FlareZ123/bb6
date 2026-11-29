import BB429DoubleResonanceSource
import BB429TripleFilter

namespace BB429.CoarseExit
open BB429.DoubleResonance
set_option maxHeartbeats 20000000

/-- The true-phase separated return argument works for the next, mod-eight
    deviation. The zero-leading obstruction is now 72+216*C rather than
    18+216*C. All nonzero-leading and evacuation steps are unchanged. -/
theorem return_nonresonant_mod8 (p : State) (s : Nat) (d P x y : Int)
    (hodd : p.2%2=1) (hph : phaseOf p=true) (hr : 360≤Vc p)
    (hd : 0<d) (hd8 : d%8=0) (hres : ∀ e : Nat → Bool, d≠72+216*word4 e (2*s)) (hx : 0≤x) (hy : 153<y)
    (hdef : defect x y=-18)
    (hU : Uc p=lowA s d*P+x) (hV : Vc p=lowR s*P+y)
    (hsep : 3*cap (budget x y (lowL s)) (lowL s)+39<P)
    (n : Nat) (hbound : (4:Int)^n>lowR s*P+y+42*(lowL s+n)+72) :
    ∃ k t, 0<k ∧ k≤2*(lowL s+n) ∧ run k p=some t ∧ isSection t := by
  classical
  by_cases hex : ∃ k t, 0<k ∧ k≤2*lowL s ∧ run k p=some t ∧ isSection t
  · obtain ⟨k,t,hk,hkn,hrun,hs⟩ := hex
    exact ⟨k,t,hk,by omega,hrun,hs⟩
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
    have hphys : Physical U V (lowL s) := by intro j hj; simp [U,V,Uc,Vc]; omega
    have hmid := lead_middle s d P x y U V e hx (by omega) hU' hV' (phase_blocks_weaken U V e ph _ hb) hphys hsep
    have hlead : 3*lead (lowR s) (lowA s d) e i=2*lowR s := by
      rcases hmid with h|h
      · have hreson := lead_zero_mod_eight s d e hd8 h.1
        exact False.elim (hres _ hreson.2.2)
      · exact h.1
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
    have herr := errors P (lowR s) (lowA s d) x y (lowL s) (lowL s) U V e hx (by omega) (by omega) hU' hV' (phase_blocks_weaken U V e ph _ hb) i (by dsimp [i,lowL]; omega)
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

/-- A rejected low prefix of the exact double-resonance numerator suffices
    to evacuate the next separated true-phase excursion. This theorem
    composes the arithmetic pruning criterion with actual accelerator run
    semantics; it does not assert that an arbitrary root reaches the phase. -/
theorem third_return_of_prefix (p : State) (s : Nat) (d P x y : Int)
    (c N Q M inv : Int) (ds ts : List Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length)
    (hinv : (27*c*inv)%4^(ds.length-1)=1%4^(ds.length-1))
    (hdelta : c*(d-72)=numList c N Q M (ds++ts))
    (hbad : ∀ D : List Bool, ((numList c N Q M ds/8)*inv)%4^(ds.length-1)≠value D)
    (hodd : p.2%2=1) (hph : phaseOf p=true) (hr : 360≤Vc p)
    (hd : 0<d) (hd8 : d%8=0) (hx : 0≤x) (hy : 153<y)
    (hdef : defect x y=-18)
    (hU : Uc p=lowA s d*P+x) (hV : Vc p=lowR s*P+y)
    (hsep : 3*cap (budget x y (lowL s)) (lowL s)+39<P)
    (n : Nat) (hbound : (4:Int)^n>lowR s*P+y+42*(lowL s+n)+72) :
    ∃ k t, 0<k ∧ k≤2*(lowL s+n) ∧ run k p=some t ∧ isSection t := by
  apply return_nonresonant_mod8 p s d P x y hodd hph hr hd hd8 _ hx hy hdef hU hV hsep n hbound
  intro e
  have h := no_third_of_prefix c N Q M inv d ds ts hc hB hQ hlen hinv hdelta hbad (digits e (2*s))
  rw [digits_word4] at h
  exact h

#print axioms return_nonresonant_mod8
#print axioms third_return_of_prefix

end BB429.CoarseExit

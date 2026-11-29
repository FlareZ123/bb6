import BB429OddBurstPump
import BB429CoarseExitExtended

namespace BB429.CoarseExit
open BB429.LowReturnBand BB429.LowBoundary BB429.OddBurstPump
set_option maxHeartbeats 12000000

/-- An even non-F state always succeeds and resets, including equality
    rows, not just the strictly subdiagonal branch. -/
theorem even_nonF_section (u w : Nat) (he : w%2=0) (hF : ¬ 2*u+3≤w) :
    ∃ t, next (u,w)=some t ∧ isSection t := by
  by_cases h : w<2*u
  · have hs := even_exit u w he h
    by_cases hr : (2*u+w)%4=2
    · exact ⟨(0,2*u+w+10),by simpa [hr] using hs,by simp [isSection]⟩
    · exact ⟨(11,2*u+w-2),by simpa [hr] using hs,by simp [isSection]⟩
  · by_cases hz : w=2*u+2
    · exact ⟨(0,4*u+18),by simp [next,hF,hz],by simp [isSection]⟩
    · have hz' : w=2*u := by omega
      exact ⟨(0,4*u+12),by simp [next,hF,hz'],by simp [isSection]⟩

/-- A short F burst either resets at its even boundary or creates a
    strictly positive corridor gap large enough for a six-step exit. -/
theorem finite_F_above_or_section (u w X : Nat)
    (hX : 1000000≤X) (ho : w%2=1)
    (hRlo : 72*X≤2*u+w) (hRhi : 1000*(2*u+w)≤72002*X)
    (hsmall : 300*(u+3)≤801*X)
    (hgap : 1728*X+1000*(2*u+w+12)≤48000*(u+3)) :
    ∃ k t, 0<k ∧ k≤10 ∧ run k (u,w)=some t ∧ isSection t := by
  let v := 8*(u+3)-3
  let z := 2*u+w+9-2*v
  have hv : v+3=(u+3)*2^3 := by dsimp [v]; omega
  have hz : 2*v+z=2*u+w+3*3 := by dsimp [v,z]; omega
  have hb := section_burst u 3 w v z hv hz
  have he : z%2=0 := by omega
  by_cases hF : 2*v+3≤z
  · let p : State := (2*v+3,z-2*v-3)
    have hn : next (v,z)=some p := by simp [next,hF,p]
    have hrun : run 4 (u,w)=some p := by rw [show 4=3+1 by decide,run_add,hb]; simp [run,hn]
    have hodd : p.2%2=1 := by dsimp [p]; omega
    have hRank : 2*p.1+p.2=2*u+w+12 := by dsimp [p]; omega
    have hu4 : p.1+3=16*(u+3) := by dsimp [p,v]; omega
    have hRankI : 2*(p.1:Int)+(p.2:Int)=2*(u:Int)+(w:Int)+12 := by exact_mod_cast hRank
    have hu4I : (p.1:Int)+3=16*((u:Int)+3) := by exact_mod_cast hu4
    have hV : Vc p=3*(2*(u:Int)+(w:Int)+12) := by simp [Vc]; omega
    have hU : Uc p=96*((u:Int)+3) := by simp [Uc]; omega
    have hgI : 1728*(X:Int)+1000*(2*(u:Int)+(w:Int)+12)≤48000*((u:Int)+3) := by exact_mod_cast hgap
    have hX' : 1000000≤(X:Int) := by exact_mod_cast hX
    have hRlo' : 72*(X:Int)≤2*(u:Int)+(w:Int) := by exact_mod_cast hRlo
    have hRhi' : 1000*(2*(u:Int)+(w:Int))≤72002*(X:Int) := by exact_mod_cast hRhi
    have hg : 10*(X:Int)≤corridorGap p := by
      unfold corridorGap defect
      rw [hU,hV]
      cases hp : phaseOf p <;> simp [phaseDefect] <;> omega
    have hr : 360≤Vc p := by omega
    have hbig : (4:Int)^3*corridorGap p>Vc p+42*(3:Nat)+72 := by change 64*corridorGap p>Vc p+126+72; omega
    obtain ⟨k,t,hk,hkn,ht,hs⟩ := above_return p hodd hr (by omega) 3 hbig
    exact ⟨4+k,t,by omega,by omega,by rw [run_add,hrun,Option.bind_some,ht],hs⟩
  · obtain ⟨t,ht,hs⟩ := even_nonF_section v z he hF
    exact ⟨4,t,by decide,by decide,by rw [show 4=3+1 by decide,run_add,hb]; simp [run,ht],hs⟩

/-- The normalized Cantor gap not covered by the geometric return bands.
    Both scale parities lead to the same finite F-escape mechanism. -/
theorem low_word_gap_from_phase (u d X : Nat)
    (hX : 1000000≤X) (hd : 6≤d) (he : d%2=0) (hp : (u+1)%4=d%4)
    (hClo : 72*X≤3*u+d) (hChi : 1000*(3*u+d)≤72001*X)
    (hcase : (X≤d ∧ 1000*d≤1053*X) ∨ (4*X≤d ∧ 1000*d≤4212*X)) :
    ∃ k t, 0<k ∧ k≤16 ∧ run k (LowReturnBand.phase u d)=some t ∧ isSection t := by
  have hguard : 5*d+7≤u := by rcases hcase with h|h <;> omega
  let v := u+8-5*d
  let D := 16*d
  have hb := cycle u d hd he hp hguard
  change run 4 (LowReturnBand.phase u d)=some (LowReturnBand.phase v D) at hb
  have hph : (v+1)%4=D%4 := cycle_phase u d hp hguard
  have hD : 6≤D := by dsimp [D]; omega
  have hDe : D%2=0 := by dsimp [D]; omega
  have hcoord : 3*v+D=3*u+d+24 := by dsimp [v,D]; omega
  have hvodd : v%2=1 := by omega
  rcases hcase with ⟨hl,hh⟩|⟨hl,hh⟩
  · have hv : D+19≤v := by dsimp [D] at *; omega
    have hpair := two_step v D hD hDe hph hv
    let a := v+6-D
    let b := v+14+3*D
    change run 2 (LowReturnBand.phase v D)=some (a,b) at hpair
    have hrank : 2*a+b=3*u+d+50 := by dsimp [a,b]; omega
    have ha : 3*(a+3)+64*d=3*u+d+51 := by dsimp [a,D] at *; omega
    have hbo : b%2=1 := by dsimp [b]; omega
    obtain ⟨k,t,hk,hkn,ht,hs⟩ := finite_F_above_or_section a b X hX hbo
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨4+2+k,t,by omega,by omega,by rw [run_add,run_add,hb,Option.bind_some,hpair,Option.bind_some,ht],hs⟩
  · let b := v+12+D
    have hbo : b%2=1 := by dsimp [b]; omega
    have hrank : 2*v+b=3*u+d+36 := by dsimp [b]; omega
    have ha : 3*(v+3)+16*d=3*u+d+33 := by dsimp [D] at hcoord; omega
    obtain ⟨k,t,hk,hkn,ht,hs⟩ := finite_F_above_or_section v b X hX hbo
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨4+k,t,by omega,by omega,by rw [run_add,hb,Option.bind_some]; simpa [LowReturnBand.phase,b] using ht,hs⟩

#print axioms BB429.CoarseExit.even_nonF_section
#print axioms BB429.CoarseExit.finite_F_above_or_section
#print axioms BB429.CoarseExit.low_word_gap_from_phase
end BB429.CoarseExit

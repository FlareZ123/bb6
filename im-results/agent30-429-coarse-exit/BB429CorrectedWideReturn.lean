import BB429DoubleWideEndpoint
import BB429CorrectedRoster

namespace BB429.CoarseExit
open BB429.DoubleResonance

/-- Every checked comparable-scale certificate gives an actual section
    return in the wide separation regime, including exact offset 3.
    The original c≤m hypothesis is unnecessary. -/
theorem actual_double_corrected_wide_return (s j I K k : Nat) (d P P2 : Int)
    (U V U2 V2 : Nat → Int) (e ph e2 ph2 : Nat → Bool) (q p : State)
    (z : CorrectedCert) (hzr : z.valid=true)
    (hm : 64≤j+s) (hmk : 16*k+32≤j+s)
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
    (hP2 : P2=(2:Int)^K) (hphase : phaseOf p=true)
    (hC : (4:Int)^k≤value (digits (fun a=> !e a) (2*s)))
    (hC' : 3*value (digits (fun a=> !e a) (2*s))≤4*(4:Int)^k)
    (hfz : z.cut≤k)
    (hpz : value (digits (fun a=> !e a) (2*s))/4^(k-z.f)=z.p)
    (hB : (4:Int)^(2*k+z.b)≤value (digits e2 I))
    (hBhi : value (digits e2 I)<4^(2*k+z.b+1)) :
    ∃ t v, 0<t ∧ t≤8*(j+s)+28 ∧ run t p=some v ∧ isSection v := by
  let C := digits (fun a=> !e a) (2*s)
  let B := digits e2 I
  let c := 1+12*value C
  let N := count 0 C
  let Q := N+firstSum 0 C
  let delta := (p.2:Int)-(p.1:Int)-12
  obtain ⟨hscale,hnum,_,_,_⟩ := actual_double_resonance_full s j I K d P P2 U V U2 V2 e ph e2 ph2 q p
    hres hz ht hf hU hV hs hstart hUq hVq hres2 ha hK hU2 hV2 hs2 hstart2 hpU hpV
  have hwide := wide_coefficient_bound C k (j+s) hmk hC'
  change c*(delta-72)=(3*value B+1)*(81*value B-9*c*c+6*Q+c*(23-4*N+4*count 0 B))-75*c-c*(secondSum 0 B+12*count 0 B*value B) at hnum
  have hnum' : c*(delta-72)=numList c N Q (count 0 B) B := by
    simp only [numList,numerator,ell,lowSum_eq,Int.zero_add]
    grind +ring
  have hthird : ∀ D : List Bool, delta≠72+216*value D := by
    intro D hd
    have hno := correctedCert_no_third z C B D k hzr hfz hC hC' hpz hB hBhi
    change numList c N Q (count 0 B) B≠216*c*value D at hno
    apply hno
    rw [←hnum',hd]
    grind +ring
  exact actual_double_wide_return s j I K d P P2 U V U2 V2 e ph e2 ph2 q p
    hres hz ht hf hU hV hs hstart hUq hVq hres2 ha hK hU2 hV2 hs2 hstart2 hpU hpV hm hwide hP2 hphase hthird

#print axioms actual_double_corrected_wide_return
end BB429.CoarseExit

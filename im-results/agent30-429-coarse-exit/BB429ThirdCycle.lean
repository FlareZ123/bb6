import BB429TripleReturn

namespace BB429.CoarseExit
open BB429.DoubleResonance
set_option maxHeartbeats 12000000

/-- Exact coordinates after low-side cycles from a true-phase second endpoint. -/
theorem third_cycle_coordinates (u0 u d s j : Nat) (z : Int)
    (hcoord : 3*u0+d+24*j=3*u+d*16^j)
    (hV : Vc (u0,u0+12+d)=216*(16:Int)^(s+j)+z) :
    Uc (u,u+12+d*16^j)=lowA s d*(16:Int)^j+(2*(z/3)-6+48*(j:Int)) ∧
    Vc (u,u+12+d*16^j)=lowR s*(16:Int)^j+(z+72*(j:Int)) ∧
    defect (2*(z/3)-6+48*(j:Int)) (z+72*(j:Int))=-18 := by
  have hc := congrArg (fun n : Nat => (n:Int)) hcoord
  push_cast at hc
  simp [Vc] at hV
  push_cast at hV
  rw [Int.pow_add] at hV
  have hz : z%3=0 := by omega
  have hz3 : 3*(z/3)=z := by omega
  simp [Uc,Vc,lowA,lowR,defect]
  push_cast
  constructor
  · grind +ring
  · constructor <;> grind +ring

theorem third_cycle_target (u0 d j : Nat)
    (hguard : 16*(d*16^j)+21≤3*u0+d+24*j) :
    ∃ u : Nat, 3*u0+d+24*j=3*u+d*16^j ∧ 5*(d*16^j)+7≤u := by
  let C := 3*u0+d+24*j
  let D := d*16^j
  have hmod : D%3=d%3 := by dsimp [D]; rw [Nat.mul_mod,Nat.pow_mod]; simp
  have hCD : C%3=D%3 := by dsimp [C]; omega
  let u := (C-D)/3
  refine ⟨u,?_,?_⟩ <;> dsimp [u,C,D] at * <;> omega

/-- Construct the third separated excursion from the second endpoint itself. -/
theorem double_endpoint_return (u0 d s j n : Nat) (z : Int)
    (hd : 6≤d) (hd8 : d%8=0) (hphase : (u0+1)%4=d%4)
    (hV : Vc (u0,u0+12+d)=216*(16:Int)^(s+j)+z)
    (hguard : 16*(d*16^j)+21≤3*u0+d+24*j)
    (hx : 0≤2*(z/3)-6+48*(j:Int)) (hy : 153<z+72*(j:Int))
    (hr : 360≤216*(16:Int)^(s+j)+z+72*(j:Int))
    (hsep : 3*cap (budget (2*(z/3)-6+48*(j:Int)) (z+72*(j:Int)) (lowL s)) (lowL s)+39<(16:Int)^j)
    (hbound : (4:Int)^n>lowR s*(16:Int)^j+(z+72*(j:Int))+42*(lowL s+n)+72)
    (hres : ∀ e : Nat → Bool, (d:Int)≠72+216*word4 e (2*s)) :
    ∃ k t, 0<k ∧ k≤4*j+2*(lowL s+n) ∧ run k (u0,u0+12+d)=some t ∧ isSection t := by
  obtain ⟨u,hcoord,hg⟩ := third_cycle_target u0 d j hguard
  obtain ⟨hc,hph,he⟩ := LowReturnBand.cycles j u0 d u hd (by omega) hphase hcoord hg
  obtain ⟨hU,hV',hdef⟩ := third_cycle_coordinates u0 u d s j z hcoord hV
  let p := LowReturnBand.phase u (d*16^j)
  have ho : p.2%2=1 := by simp [p,LowReturnBand.phase]; omega
  have hp : phaseOf p=true := by simp [p,phaseOf,LowReturnBand.phase]; omega
  have hRank : 360≤Vc p := by
    change 360≤Vc (u,u+12+d*16^j)
    rw [hV']
    rw [Int.pow_add] at hr
    simp [lowR]
    grind +ring
  obtain ⟨k,t,hk,hkn,hrun,hs⟩ := return_nonresonant_mod8 p s d ((16:Int)^j)
    (2*(z/3)-6+48*(j:Int)) (z+72*(j:Int)) ho hp hRank (by omega) (by omega)
    hres hx hy hdef hU hV' hsep n hbound
  refine ⟨4*j+k,t,by omega,by omega,?_,hs⟩
  change run (4*j+k) (LowReturnBand.phase u0 d)=some t
  rw [run_add,hc,Option.bind_some]
  exact hrun

/-- Evacuate the double endpoint using any rejected second-word low prefix. -/
theorem double_endpoint_return_of_prefix (u0 d s j n : Nat) (z : Int)
    (c N Q M inv : Int) (ds ts : List Bool)
    (hc : c%4=1) (hB : value ds%4=1) (hQ : Q%4=N%4) (hlen : 1≤ds.length)
    (hinv : (27*c*inv)%4^(ds.length-1)=1%4^(ds.length-1))
    (hdelta : c*((d:Int)-72)=numList c N Q M (ds++ts))
    (hbad : ∀ D : List Bool, ((numList c N Q M ds/8)*inv)%4^(ds.length-1)≠value D)
    (hd : 6≤d) (hd8 : d%8=0) (hphase : (u0+1)%4=d%4)
    (hV : Vc (u0,u0+12+d)=216*(16:Int)^(s+j)+z)
    (hguard : 16*(d*16^j)+21≤3*u0+d+24*j)
    (hx : 0≤2*(z/3)-6+48*(j:Int)) (hy : 153<z+72*(j:Int))
    (hr : 360≤216*(16:Int)^(s+j)+z+72*(j:Int))
    (hsep : 3*cap (budget (2*(z/3)-6+48*(j:Int)) (z+72*(j:Int)) (lowL s)) (lowL s)+39<(16:Int)^j)
    (hbound : (4:Int)^n>lowR s*(16:Int)^j+(z+72*(j:Int))+42*(lowL s+n)+72)
    : ∃ k t, 0<k ∧ k≤4*j+2*(lowL s+n) ∧ run k (u0,u0+12+d)=some t ∧ isSection t := by
  apply double_endpoint_return u0 d s j n z hd hd8 hphase hV hguard hx hy hr hsep hbound
  intro e
  have h := no_third_of_prefix c N Q M inv d ds ts hc hB hQ hlen hinv hdelta hbad (digits e (2*s))
  rw [digits_word4] at h
  exact h

#print axioms third_cycle_coordinates
#print axioms third_cycle_target
#print axioms double_endpoint_return
#print axioms double_endpoint_return_of_prefix

end BB429.CoarseExit

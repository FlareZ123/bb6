import F421EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z)
open F421DrainPlan (Row)

/-- A unit-P unmarked row is consumed by the even return. Its former Q
    separator becomes a literal zero-pair barrier, so the following drain
    acts on exactly the two earlier marked rows, independently of the tail. -/
theorem unitCollapseReturn (a b p₁ q₁ p₂ q₂ r p₃ : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 1≤p₁) (hq₁ : 2≤q₁) (hp₂ : 1≤p₂) (hq₂ : 2≤q₂)
    (hr : 2≤r) (hp₃ : 1≤p₃) :
    reaches 2
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++P++rep Q r++rep P p₃++Z++U)
      (rep P (a+2)++rep Q (b+1)++rep P (p₁-1)++Z++rep Q q₁++rep P (p₂-1)++Z++rep Q q₂++Z++rep Q r++rep P (p₃-1)++Q++U) := by
  have h := Regular.principalEven a (b-2) (p₁-1) [(q₁-2,p₂-1),(q₂-2,0),(r-2,p₃-1)] U
  refine ⟨8*a+Regular.segCost (b-2,p₁-1)+Regular.costs [(q₁-2,p₂-1),(q₂-2,0),(r-2,p₃-1)]+16,by omega,?_⟩
  have hq : Q++rep Q b=rep Q (b+1) := by
    change rep Q 1++rep Q b=rep Q (b+1)
    rw [←Regular.repAdd,Nat.add_comm]
  simpa only [Regular.inputs,Regular.outputs,Regular.segInput,Regular.segOutput,List.flatMap_cons,List.flatMap_nil,Prod.fst,Prod.snd,
    show rep P 1=P by simp [rep],show rep P 0=[] by rfl,List.nil_append,List.append_nil,show b-2+2=b by omega,show p₁-1+1=p₁ by omega,
    show q₁-2+2=q₁ by omega,show p₂-1+1=p₂ by omega,show q₂-2+2=q₂ by omega,
    show r-2+2=r by omega,show p₃-1+1=p₃ by omega,←List.append_assoc Q (rep Q b),hq,List.append_assoc] using h

theorem unitCollapseDrain (a b p₁ q₁ p₂ q₂ : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 5≤p₁) (hq₁ : 2≤q₁) (hp₂ : 3≤p₂) (hq₂ : 2≤q₂) :
    reaches 3
      (rep P a++rep Q b++rep P (p₁-1)++Z++rep Q q₁++rep P (p₂-1)++Z++rep Q q₂++U)
      (rep P (a+6)++rep Q (b+3)++rep P (p₁-4)++rep Q (q₁+2)++rep P (p₂-2)++rep Q (q₂+1)++U) := by
  let cs : List Row := [⟨p₂-1,q₂,true⟩,⟨p₁-1,q₁,true⟩]
  have hc : F421DrainPlan.count 0 cs=3 := by
    simp [cs,F421DrainPlan.count,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₂-1),Nat.min_eq_right (by omega : 3≤p₁-1)]
  have hg : F421DrainPlan.good 0 cs := by
    simp [cs,F421DrainPlan.good,F421DrainPlan.goodRow,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₂-1)]
    omega
  have hf : F421DrainPlan.finish 0 cs=[⟨p₂-2,q₂+1,false⟩,⟨p₁-4,q₁+2,false⟩] := by
    simp [cs,F421DrainPlan.finish,F421DrainPlan.finishRow,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₂-1),Nat.min_eq_right (by omega : 3≤p₁-1)]
    omega
  have h := GeneralDrain.generalDrain cs a b U hb hg
  rw [hc,hf] at h
  simpa [reaches,cs,GeneralDrain.farWord,GeneralDrain.nearWord,GeneralDrain.rowWord,List.append_assoc] using h

theorem unitCollapseReturnDrain (a b p₁ q₁ p₂ q₂ r p₃ : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 5≤p₁) (hq₁ : 2≤q₁) (hp₂ : 3≤p₂) (hq₂ : 2≤q₂)
    (hr : 2≤r) (hp₃ : 1≤p₃) :
    reaches 5
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++P++rep Q r++rep P p₃++Z++U)
      (rep P (a+8)++rep Q (b+4)++rep P (p₁-4)++rep Q (q₁+2)++rep P (p₂-2)++rep Q (q₂+1)++Z++rep Q r++rep P (p₃-1)++Q++U) := by
  have h₁ := unitCollapseReturn a b p₁ q₁ p₂ q₂ r p₃ U hb (by omega) hq₁ (by omega) hq₂ hr hp₃
  have h₂ := unitCollapseDrain (a+2) (b+1) p₁ q₁ p₂ q₂ (Z++rep Q r++rep P (p₃-1)++Q++U) (by omega) hp₁ hq₁ hp₂ hq₂
  simp only [List.append_assoc] at h₁ h₂ ⊢
  exact reachesTrans h₁ h₂

#print axioms unitCollapseReturnDrain
end BB6Coverage.Agent41F421.EpochWords

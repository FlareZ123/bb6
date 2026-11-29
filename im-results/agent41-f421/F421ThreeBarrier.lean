import F421ZeroBarrier

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421DrainPlan (Row)

/-- Three marked rows drain in seven macros, with no condition on the suffix. -/
theorem threeMarkedDrain (a b p₁ q₁ p₂ q₂ p₃ q₃ : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 8≤p₁) (hq₁ : 2≤q₁) (hp₂ : 4≤p₂) (hq₂ : 2≤q₂)
    (hp₃ : 2≤p₃) (hq₃ : 2≤q₃) :
    reaches 7
      (rep P a++rep Q b++rep P p₁++Z++rep Q q₁++rep P p₂++Z++rep Q q₂++rep P p₃++Z++rep Q q₃++U)
      (rep P (a+14)++rep Q (b+7)++rep P (p₁-7)++rep Q (q₁+4)++rep P (p₂-3)++rep Q (q₂+2)++rep P (p₃-1)++rep Q (q₃+1)++U) := by
  let cs : List Row := [⟨p₃,q₃,true⟩,⟨p₂,q₂,true⟩,⟨p₁,q₁,true⟩]
  have hc : F421DrainPlan.count 0 cs=7 := by
    simp [cs,F421DrainPlan.count,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₃),Nat.min_eq_right (by omega : 3≤p₂),Nat.min_eq_right (by omega : 7≤p₁)]
  have hg : F421DrainPlan.good 0 cs := by
    simp [cs,F421DrainPlan.good,F421DrainPlan.goodRow,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₃),Nat.min_eq_right (by omega : 3≤p₂)]
    omega
  have hf : F421DrainPlan.finish 0 cs=[⟨p₃-1,q₃+1,false⟩,⟨p₂-3,q₂+2,false⟩,⟨p₁-7,q₁+4,false⟩] := by
    simp [cs,F421DrainPlan.finish,F421DrainPlan.finishRow,F421DrainPlan.nextH,F421DrainPlan.terminals,F421DrainPlan.visits,F421DrainPlan.bit,Nat.min_eq_right (by omega : 1≤p₃),Nat.min_eq_right (by omega : 3≤p₂),Nat.min_eq_right (by omega : 7≤p₁)]
  have h := GeneralDrain.generalDrain cs a b U hb hg
  rw [hc,hf] at h
  simpa [reaches,cs,GeneralDrain.farWord,GeneralDrain.nearWord,GeneralDrain.rowWord,List.append_assoc] using h

/-- The three-row odd E return, followed by the local drain. -/
theorem oddEThreeDrain (a b p₁ q₁ p₂ q₂ p₃ : Nat) (U : List Bool)
    (ha : 1≤a) (hb : 8≤b) (hp₁ : 3≤p₁) (hq₁ : 4≤q₁) (hp₂ : 3≤p₂)
    (hq₂ : 2≤q₂) (hp₃ : 3≤p₃) :
    reaches 9
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃++E++U)
      (rep P 15++rep Q (a+8)++rep P (b-7)++rep Q (p₁+3)++rep P (q₁-3)++rep Q (p₂+1)++rep P (q₂-1)++rep Q p₃++P++U) := by
  let ss : List Regular.Seg := [(b-2,p₁-1),(q₁-2,p₂-1),(q₂-2,p₃-1)]
  have h := Regular.principalOddE a ss U
  have hi : Regular.inputs ss=rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃ := by
    simp [ss,Regular.inputs,Regular.segInput,show b-2+2=b by omega,show p₁-1+1=p₁ by omega,
      show q₁-2+2=q₁ by omega,show p₂-1+1=p₂ by omega,show q₂-2+2=q₂ by omega,show p₃-1+1=p₃ by omega,List.append_assoc]
  have ho : Regular.oddOutputs ss=rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++Z++rep Q (p₃-1) := by
    simp [ss,Regular.oddOutputs,Regular.oddOutputOne,show b-2+2=b by omega,show q₁-2+2=q₁ by omega,show q₂-2+2=q₂ by omega,List.append_assoc]
  rw [hi,ho] at h
  have h₁ : reaches 2 _ _ := ⟨_,by omega,h⟩
  have h₂ := threeMarkedDrain 1 (a+1) b (p₁-1) q₁ (p₂-1) q₂ (p₃-1) (P++U)
    (by omega) hb (by omega) hq₁ (by omega) hq₂ (by omega)
  simp only [show 1+14=15 by decide,show a+1+7=a+8 by omega,show p₁-1+4=p₁+3 by omega,
    show p₂-1+2=p₂+1 by omega,show p₃-1+1=p₃ by omega,show rep P 1=P by simp [rep],List.append_assoc] at h₂
  simp only [List.append_assoc] at h₁ ⊢
  exact reachesTrans h₁ h₂

theorem zeroBarrierReturn3 (a b p₁ q₁ p₂ q₂ p₃ q₃ r : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 1≤p₁) (hq₁ : 2≤q₁) (hp₂ : 1≤p₂) (hq₂ : 2≤q₂) (hp₃ : 1≤p₃) (hq₃ : 1≤q₃) (hr : 1≤r) :
    reaches 2
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃++rep Q q₃++Z++rep Q r++U)
      (P++rep Q (a+1)++rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++Z++rep Q (p₃-1)++rep P q₃++E++rep Q (r-1)++U) := by
  let ss : List Regular.Seg := [(b-2,p₁-1),(q₁-2,p₂-1),(q₂-2,p₃-1)]
  have h := Regular.principalOddD a ss (q₃-1) [] ([true]++rep Q (r-1)++U)
  have hi : Regular.inputs ss=rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃ := by
    simp [ss,Regular.inputs,Regular.segInput,show b-2+2=b by omega,show p₁-1+1=p₁ by omega,
      show q₁-2+2=q₁ by omega,show p₂-1+1=p₂ by omega,show q₂-2+2=q₂ by omega,show p₃-1+1=p₃ by omega,List.append_assoc]
  have ho : Regular.oddOutputs ss=rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++Z++rep Q (p₃-1) := by
    simp [ss,Regular.oddOutputs,Regular.oddOutputOne,show b-2+2=b by omega,show q₁-2+2=q₁ by omega,show q₂-2+2=q₂ by omega,List.append_assoc]
  have hZ : [false]++Z++[true]=Z++Q := rfl
  have hQ : Q++rep Q (r-1)=rep Q r := by
    change rep Q 1++rep Q (r-1)=rep Q r
    rw [←Regular.repAdd,show 1+(r-1)=r by omega]
  have hE : Q++[true]=E := rfl
  have hin : [false]++Z++([true]++rep Q (r-1)++U)=Z++rep Q r++U := by
    calc
      _ = ([false]++Z++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = Z++rep Q r++U := by rw [hZ,List.append_assoc Z Q,hQ]
  have hout : Q++([true]++rep Q (r-1)++U)=E++rep Q (r-1)++U := by
    calc
      _ = (Q++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = _ := by rw [hE]
  rw [hi,ho,show q₃-1+1=q₃ by omega] at h
  simp only [Regular.twistInputs,Regular.outputs,List.flatMap_nil,List.append_nil] at h
  have h' : run0 table (8*a+Regular.oddCosts ss+4*q₃+Regular.costs []+13)
      (frontier (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃++rep Q q₃++Z++rep Q r++U)) =
      some (frontier (P++rep Q (a+1)++rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++Z++rep Q (p₃-1)++rep P q₃++E++rep Q (r-1)++U)) := by
    simp only [List.append_assoc] at hin hout h ⊢
    rw [hin,hout] at h
    exact h
  exact ⟨_,by omega,h'⟩

theorem zeroBarrierReturnDrain3 (a b p₁ q₁ p₂ q₂ p₃ q₃ r : Nat) (U : List Bool)
    (ha : 1≤a) (hb : 8≤b) (hp₁ : 3≤p₁) (hq₁ : 4≤q₁) (hp₂ : 3≤p₂)
    (hq₂ : 2≤q₂) (hp₃ : 3≤p₃) (hq₃ : 1≤q₃) (hr : 1≤r) :
    reaches 9
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++rep P p₃++rep Q q₃++Z++rep Q r++U)
      (rep P 15++rep Q (a+8)++rep P (b-7)++rep Q (p₁+3)++rep P (q₁-3)++rep Q (p₂+1)++rep P (q₂-1)++rep Q p₃++rep P q₃++E++rep Q (r-1)++U) := by
  have h₁ := zeroBarrierReturn3 a b p₁ q₁ p₂ q₂ p₃ q₃ r U (by omega) (by omega) (by omega) (by omega) hq₂ (by omega) hq₃ hr
  have h₂ := threeMarkedDrain 1 (a+1) b (p₁-1) q₁ (p₂-1) q₂ (p₃-1) (rep P q₃++E++rep Q (r-1)++U)
    (by omega) hb (by omega) hq₁ (by omega) hq₂ (by omega)
  simp only [show 1+14=15 by decide,show a+1+7=a+8 by omega,show p₁-1+4=p₁+3 by omega,
    show p₂-1+2=p₂+1 by omega,show p₃-1+1=p₃ by omega,show rep P 1=P by simp [rep],List.append_assoc] at h₂
  simp only [List.append_assoc] at h₁ ⊢
  exact reachesTrans h₁ h₂

#print axioms zeroBarrierReturnDrain3
#print axioms threeMarkedDrain
#print axioms oddEThreeDrain
end BB6Coverage.Agent41F421.EpochWords

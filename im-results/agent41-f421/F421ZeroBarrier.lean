import F421UnitCollapsePlan

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)

/-- A Q-run followed by Z and another Q-run causes the odd D phase.
    The return crosses the first Q-run and leaves the new E separator.
    It does not inspect the symbolic suffix U. -/
theorem zeroBarrierReturn (a b p₁ q₁ p₂ q₂ r : Nat) (U : List Bool)
    (hb : 2≤b) (hp₁ : 1≤p₁) (hq₁ : 2≤q₁) (hp₂ : 1≤p₂) (hq₂ : 1≤q₂) (hr : 1≤r) :
    reaches 2
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++Z++rep Q r++U)
      (P++rep Q (a+1)++rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++E++rep Q (r-1)++U) := by
  let ss : List Regular.Seg := [(b-2,p₁-1),(q₁-2,p₂-1)]
  have h := Regular.principalOddD a ss (q₂-1) [] ([true]++rep Q (r-1)++U)
  have hi : Regular.inputs ss=rep Q b++rep P p₁++rep Q q₁++rep P p₂ := by
    simp [ss,Regular.inputs,Regular.segInput,show b-2+2=b by omega,show p₁-1+1=p₁ by omega,
      show q₁-2+2=q₁ by omega,show p₂-1+1=p₂ by omega,List.append_assoc]
  have ho : Regular.oddOutputs ss=rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1) := by
    simp [ss,Regular.oddOutputs,Regular.oddOutputOne,show b-2+2=b by omega,show q₁-2+2=q₁ by omega,List.append_assoc]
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
  rw [hi,ho,show q₂-1+1=q₂ by omega] at h
  simp only [Regular.twistInputs,Regular.outputs,List.flatMap_nil,List.append_nil] at h
  have h' : run0 table (8*a+Regular.oddCosts ss+4*q₂+Regular.costs []+13)
      (frontier (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++Z++rep Q r++U)) =
      some (frontier (P++rep Q (a+1)++rep P b++Z++rep Q (p₁-1)++rep P q₁++Z++rep Q (p₂-1)++rep P q₂++E++rep Q (r-1)++U)) := by
    simp only [List.append_assoc] at hin hout h ⊢
    rw [hin,hout] at h
    exact h
  exact ⟨_,by omega,h'⟩

theorem zeroBarrierReturnDrain (a b p₁ q₁ p₂ q₂ r : Nat) (U : List Bool)
    (hb : 4≤b) (hp₁ : 3≤p₁) (hq₁ : 2≤q₁) (hp₂ : 3≤p₂) (hq₂ : 1≤q₂) (hr : 1≤r) (ha : 1≤a) :
    reaches 5
      (rep P a++rep Q b++rep P p₁++rep Q q₁++rep P p₂++rep Q q₂++Z++rep Q r++U)
      (rep P 7++rep Q (a+4)++rep P (b-3)++rep Q (p₁+1)++rep P (q₁-1)++rep Q p₂++rep P q₂++E++rep Q (r-1)++U) := by
  have h₁ := zeroBarrierReturn a b p₁ q₁ p₂ q₂ r U (by omega) (by omega) hq₁ (by omega) hq₂ hr
  have h₂ := unitCollapseDrain 1 (a+1) (b+1) (p₁-1) (q₁+1) (p₂-1)
    (rep P q₂++E++rep Q (r-1)++U) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [show 1+6=7 by decide,show a+1+3=a+4 by omega,show b+1-1=b by omega,
    show b+1-4=b-3 by omega,show p₁-1+2=p₁+1 by omega,show q₁+1-1=q₁ by omega,
    show q₁+1-2=q₁-1 by omega,show p₂-1+1=p₂ by omega,show rep P 1=P by simp [rep],List.append_assoc] at h₂
  simp only [List.append_assoc] at h₁ ⊢
  exact reachesTrans h₁ h₂

#print axioms zeroBarrierReturnDrain
end BB6Coverage.Agent41F421.EpochWords

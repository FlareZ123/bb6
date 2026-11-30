import F421SaturatedBoundary
import F421Odd

namespace BB6Coverage.Agent41F421.SaturatedCarry
open BB6Coverage Agent31Pump Regular F421DrainPlan GeneralDrain

/-- Parse an arbitrary unmarked prefix, merging Q-only ghost rows. The final
Q run is the input of the odd-D bridge, not a fictitious regular segment. -/
def clearPlan (b : Nat) : List Row → List Seg × Nat
  | [] => ([],b)
  | c::cs => if c.p=0 then clearPlan (b+c.q) cs
      else let (ss,q) := clearPlan c.q cs
           ((b-2,c.p-1)::ss,q)

theorem clearPlan_word (b : Nat) (cs : List Row) (hb : 2≤b) (hg : weakLowGood cs) :
    2≤(clearPlan b cs).2 ∧
    inputs (clearPlan b cs).1++rep Q (clearPlan b cs).2=rep Q b++nearWord cs := by
  induction cs generalizing b with
  | nil => simp [clearPlan,inputs,nearWord,hb]
  | cons c cs ih =>
    obtain ⟨hm,hq⟩ := hg c (by simp)
    have ht : weakLowGood cs := fun x hx => hg x (by simp [hx])
    by_cases hp : c.p=0
    · have h := ih (b+c.q) (by omega) ht
      rw [clearPlan,if_pos hp]
      refine ⟨h.1,?_⟩
      rw [h.2,repAdd]
      simp [nearWord,rowWord,hm,hp,rep,List.append_assoc]
    · have h := ih c.q hq ht
      rcases he : clearPlan c.q cs with ⟨ss,q⟩
      rw [he] at h
      rw [clearPlan,if_neg hp,he]
      refine ⟨h.1,?_⟩
      change (segInput (b-2,c.p-1)++inputs ss)++rep Q q=_
      rw [List.append_assoc,h.2]
      simp [segInput,nearWord,rowWord,hm,show b-2+2=b by omega,show c.p-1+1=c.p by omega,List.append_assoc]

/-- Exact arbitrary-width odd crossing, with no assumptions on the suffix.
This generalizes the earlier two- and three-row zeroBarrierReturn lemmas. -/
theorem zeroBarrierSegments (a q r : Nat) (ss : List Seg) (U : List Bool)
    (hq : 1≤q) (hr : 1≤r) :
    run0 table (8*a+oddCosts ss+4*q+13)
      (frontier (rep P a++inputs ss++rep Q q++Z++rep Q r++U)) =
      some (frontier (P++rep Q (a+1)++oddOutputs ss++rep P q++E++rep Q (r-1)++U)) := by
  have h := principalOddD a ss (q-1) [] ([true]++rep Q (r-1)++U)
  have hZ : [false]++Z++[true]=Z++Q := rfl
  have hQ : Q++rep Q (r-1)=rep Q r := by
    change rep Q 1++rep Q (r-1)=rep Q r
    rw [←repAdd,show 1+(r-1)=r by omega]
  have hE : Q++[true]=E := rfl
  have hin : [false]++Z++([true]++rep Q (r-1)++U)=Z++rep Q r++U := by
    calc
      _ = ([false]++Z++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = Z++rep Q r++U := by rw [hZ,List.append_assoc Z Q,hQ]
  have hout : Q++([true]++rep Q (r-1)++U)=E++rep Q (r-1)++U := by
    calc
      _ = (Q++[true])++rep Q (r-1)++U := by simp only [List.append_assoc]
      _ = _ := by rw [hE]
  rw [show q-1+1=q by omega] at h
  simp only [twistInputs,outputs,costs,List.flatMap_nil,List.map_nil,List.sum_nil,
    List.append_nil,Nat.add_zero,List.append_assoc] at h
  simp only [List.append_assoc] at hin hout ⊢
  rw [hin,hout] at h
  exact h

#print axioms clearPlan_word
#print axioms zeroBarrierSegments
end BB6Coverage.Agent41F421.SaturatedCarry

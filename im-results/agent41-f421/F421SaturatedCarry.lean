import F421SaturatedCarryPlan
import F421GeneralDrain

namespace BB6Coverage.Agent41F421.SaturatedCarry
open BB6Coverage Agent31Pump Regular F421DrainPlan GeneralDrain

/-- Original-machine bounded carry through arbitrary safe deletions. Q-only
    ghosts are transparent and are retained as symbolic tape words. -/
theorem saturatedCarry (k a b : Nat) (cs : List Row) (U : List Bool)
    (hb : 2≤b) (hg : F421SaturatedCarryPlan.safe k cs) :
    ∃ n, k≤n ∧ run0 table n
      (frontier (rep P a++rep Q b++nearWord cs++U)) =
      some (frontier (rep P (a+2*k)++rep Q (b+k)++nearWord (F421SaturatedCarryPlan.finish k cs)++U)) := by
  induction k generalizing a b cs with
  | zero => exact ⟨0,by omega,by simp [F421SaturatedCarryPlan.finish_zero,run0]⟩
  | succ k ih =>
    obtain ⟨ls,c,us,he,hm,hp,hl,hdec⟩ := F421SaturatedCarryPlan.split (k+1) cs (by omega) hg
    have hlo : lowGood ls := hl
    obtain ⟨n,hn,hr⟩ := carryGhosts a b ls c (nearWord us++U) hb hp hm hlo
    have hr' : run0 table n (frontier (rep P a++rep Q b++nearWord cs++U)) =
        some (frontier (rep P (a+2)++rep Q (b+1)++nearWord (F421SaturatedCarryPlan.dec cs)++U)) := by
      rw [he] at ⊢
      have hd : F421SaturatedCarryPlan.dec (ls++c::us)=ls.map lowStep++termStep c::us := he ▸ hdec
      rw [hd]
      simpa only [GeneralDrain.nearAppend,GeneralDrain.nearWord,List.flatMap_append,List.flatMap_cons,List.append_assoc] using hr
    have hplan := F421SaturatedCarryPlan.dec_plan (k+1) cs (by omega) hg
    obtain ⟨m,hm',hr2⟩ := ih (a+2) (b+1) (F421SaturatedCarryPlan.dec cs) (by omega) (by simpa using hplan.1)
    have hf : F421SaturatedCarryPlan.finish (k+1) cs=F421SaturatedCarryPlan.finish k (F421SaturatedCarryPlan.dec cs) := by simpa using hplan.2
    have ha : a+2+2*k=a+2*(k+1) := by omega
    have hbb : b+1+k=b+(k+1) := by omega
    rw [ha,hbb,←hf] at hr2
    exact ⟨n+m,by omega,join0 hr' hr2⟩

#print axioms saturatedCarry
end BB6Coverage.Agent41F421.SaturatedCarry

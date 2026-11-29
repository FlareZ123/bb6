import F421StrictCarryPlan
import F421GeneralDrain

namespace BB6Coverage.Agent41F421.StrictCarry
open BB6Coverage Agent31Pump Regular F421DrainPlan GeneralDrain
open F421StrictCarryPlan (dec)

/-- Exact source-level execution of a truncated binary carry with no row
    deletion. The number of macro cycles can be exponentially large. -/
theorem strictCarry (k a b : Nat) (cs : List Row) (U : List Bool)
    (hb : 2≤b) (hg : F421StrictCarryPlan.good k cs) :
    ∃ n, k≤n ∧ run0 table n
      (frontier (rep P a++rep Q b++nearWord cs++U)) =
      some (frontier (rep P (a+2*k)++rep Q (b+k)++nearWord (F421StrictCarryPlan.finish k cs)++U)) := by
  induction k generalizing a b cs with
  | zero => exact ⟨0,by omega,by simp [F421StrictCarryPlan.finish_zero,run0]⟩
  | succ k ih =>
    obtain ⟨ls,c,us,he,hm,hp,hl,hdec⟩ := F421StrictCarryPlan.split (k+1) cs (by omega) hg
    have hlo : lowGood ls := fun x hx => ⟨(hl x hx).1,Or.inr (hl x hx).2.1,(hl x hx).2.2⟩
    obtain ⟨n,hn,hr⟩ := carryGhosts a b ls c (nearWord us++U) hb hp hm hlo
    have hr' : run0 table n (frontier (rep P a++rep Q b++nearWord cs++U)) =
        some (frontier (rep P (a+2)++rep Q (b+1)++nearWord (dec cs)++U)) := by
      rw [he] at ⊢
      have hd : dec (ls++c::us)=ls.map lowStep++termStep c::us := he ▸ hdec
      rw [hd]
      simpa only [GeneralDrain.nearAppend,GeneralDrain.nearWord,List.flatMap_append,List.flatMap_cons,List.append_assoc] using hr
    have hplan := F421StrictCarryPlan.dec_plan (k+1) cs (by omega) hg
    have hg' : F421StrictCarryPlan.good k (dec cs) := by simpa using hplan.1
    have hf : F421StrictCarryPlan.finish (k+1) cs=F421StrictCarryPlan.finish k (dec cs) := by simpa using hplan.2
    obtain ⟨m,hm',hr2⟩ := ih (a+2) (b+1) (dec cs) (by omega) hg'
    have ha : a+2+2*k=a+2*(k+1) := by omega
    have hbb : b+1+k=b+(k+1) := by omega
    rw [ha,hbb,←hf] at hr2
    exact ⟨n+m,by omega,join0 hr' hr2⟩

#print axioms strictCarry
end BB6Coverage.Agent41F421.StrictCarry

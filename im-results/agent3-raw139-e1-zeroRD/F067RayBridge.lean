import F067RayBulk
import FastThreeHoleAudit
import WeightedTNF
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3F067
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
def ctr : PartialMachine := fromCodes [7,9,11,12,14,3,22,16,24,13,6,0]
theorem table_match : ctr = BB6BlockFAR.partialTable machine := BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)
theorem run_sound (m : Machine) (hm : compatible ctr m) (n : Nat) (c : Config) (x y : BB6BlockFAR.Prim)
    (hr : BB6BlockFAR.Related c x) (hs : BB6BlockFAR.run machine n x = some y) :
    ∃ c', BB6Coverage.run m n c = some c' ∧ BB6BlockFAR.Related c' y := by
  induction n generalizing c x with
  | zero => exact ⟨c,rfl,Option.some.inj hs ▸ hr⟩
  | succ n ih =>
    cases ht : BB6BlockFAR.primStep machine x with
    | none => simp [BB6BlockFAR.run,ht] at hs
    | some z =>
      have hm' : compatible (BB6BlockFAR.partialTable machine) m := table_match ▸ hm
      obtain ⟨c',hc',hz⟩ := BB6BlockFAR.related_step machine m hm' c x z hr ht
      obtain ⟨c'',hc'',hy⟩ := ih c' z hz (by simpa [BB6BlockFAR.run,ht] using hs)
      refine ⟨c'',?_,hy⟩
      rw [show n+1=1+n by omega, BB6Coverage.run_append]
      have h1 : BB6Coverage.run m 1 c = some c' := by simpa [BB6Coverage.run] using hc'
      rw [h1]; exact hc''
theorem missing_only (x : BB6BlockFAR.Prim) (h : (BB6BlockFAR.primStep machine x).isNone) : x.q = 4 ∧ x.r 0 = false := by
  have hnone : machine x.q (x.r 0) = none := by
    cases hm : machine x.q (x.r 0) with
    | none => rfl
    | some mv => cases hd : mv.right <;> simp [BB6BlockFAR.primStep,hm,hd] at h
  rcases x with ⟨q,l,r⟩
  change machine q (r 0) = none at hnone
  change q = 4 ∧ r 0 = false
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hlt := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hcases with hq | hq | hq | hq | hq | hq <;> subst q <;> cases hr : r 0 <;> rw [hr] at hnone <;>
    first | exact ⟨rfl,rfl⟩ | contradiction
theorem reached_of_source (m : Machine) (hm : compatible ctr m) (n : Nat) (x : BB6BlockFAR.Prim)
    (hs : BB6BlockFAR.run machine n BB6BlockFAR.primBlank = some x) (hh : (BB6BlockFAR.primStep machine x).isNone) :
    ∃ c, BB6Coverage.run m n BB6Coverage.blank = some c ∧ readSlot c = (4,false) := by
  obtain ⟨c,hc,hr⟩ := run_sound m hm n _ _ x BB6BlockFAR.related_blank hs
  obtain ⟨hq,hbit⟩ := missing_only x hh
  refine ⟨c,hc,?_⟩
  change (c.state,c.tape c.head) = (4,false)
  exact Prod.ext (hr.1.trans hq) ((by simpa using hr.2.2 0 : c.tape c.head = x.r 0).trans hbit)
theorem rest (s : Slot) (h : s ≠ (4,false)) : ∃ mv, ctr s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hlt := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hcases with hq | hq | hq | hq | hq | hq <;> subst q <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (h rfl)
theorem weighted_of_source (n : Nat) (x : BB6BlockFAR.Prim)
    (hs : BB6BlockFAR.run machine n BB6BlockFAR.primBlank = some x) (hh : (BB6BlockFAR.primStep machine x).isNone) : Cover (WeightedBound (n+6)) ctr := by
  apply Cover.leaf
  intro m hm
  cases ht : m (4,false) with
  | some mv =>
    apply weighted_never
    apply all_ordinary_never
    intro s
    by_cases hslot : s = (4,false)
    · subst s; exact ⟨mv,ht⟩
    · obtain ⟨u,hu⟩ := rest s hslot
      exact ⟨u,hm s _ hu⟩
  | none =>
    obtain ⟨c,hc,hslot⟩ := reached_of_source m hm n x hs hh
    have hh' : HaltsAfter m n := by
      constructor
      · change (BB6Coverage.run m n BB6Coverage.blank).isSome = true
        rw [hc]; rfl
      · change (BB6Coverage.run m n BB6Coverage.blank).bind (rawStep m) = none
        rw [hc]; simp [rawStep,hslot,ht]
    intro k delay hk hdelay
    have he := halting_time_unique m k n hk hh'
    have hlt : delay < 6 := List.mem_range.mp (List.mem_filter.mp hdelay).1
    omega
def closingMachine : Machine := fun s => (ctr s).getD none
theorem closingMachine_compatible : compatible ctr closingMachine := by
  intro s t ht
  change (ctr s).getD none = t
  rw [ht]; rfl
theorem attained_of_source (n : Nat) (x : BB6BlockFAR.Prim)
    (hs : BB6BlockFAR.run machine n BB6BlockFAR.primBlank = some x) (hh : (BB6BlockFAR.primStep machine x).isNone) : Attainable (n+1) := by
  obtain ⟨c,hc,hslot⟩ := reached_of_source closingMachine closingMachine_compatible n x hs hh
  refine ⟨closingMachine,n,⟨?_,?_⟩,rfl⟩
  · change (BB6Coverage.run closingMachine n BB6Coverage.blank).isSome = true
    rw [hc]; rfl
  · change (BB6Coverage.run closingMachine n BB6Coverage.blank).bind (rawStep closingMachine) = none
    rw [hc]; simp [rawStep,hslot,closingMachine]
    rfl
#print axioms weighted_of_source
#print axioms attained_of_source
end BB6.Agent3F067

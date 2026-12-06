import Raw55OLF990ReplayGenerated
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace BB6.Agent9OLF990Gap
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent24Raw45Pad BB6.Agent13BlankDelay
open BB6.Agent9Raw55OLF1LE990 (table)
def last : Z0 := ⟨0,true::true::true::(rep [true] 9++false::lbits finalLeft),rbits [2,5,1,6,1]⟩
theorem lastReached : Reach table 136333196 ⟨0,[],[]⟩ last := by
  have h1 : Reach table 136333184 (phys seed) (phys (.s finalLeft 9 [1,0,2,5,1,6,1])) :=
    Trace.sound exact_trace
  have h2 : Reach table 136333194 ⟨0,[],[]⟩ (phys (.s finalLeft 9 [1,0,2,5,1,6,1])) :=
    @joinR table 10 136333184 ⟨0,[],[]⟩ (phys seed) (phys (.s finalLeft 9 [1,0,2,5,1,6,1])) entry h1
  have h3 : Reach table 2 (phys (.s finalLeft 9 [1,0,2,5,1,6,1])) last :=
    exactReach (bad_sound finalLeft 9 [2,5,1,6,1])
  exact @joinR table 136333194 2 ⟨0,[],[]⟩ (phys (.s finalLeft 9 [1,0,2,5,1,6,1])) last h2 h3

theorem reachedFromReach (p : PartialMachine) (n : Nat) (last : Z0)
    (h : Reach p n ⟨0,[],[]⟩ last) (m : Machine) (hm : compatible p m) :
    ∃ c, BB6Coverage.run m n blank = some c ∧ readSlot c = (last.q,last.l.headD false) := by
  obtain ⟨z,hz,he⟩ := h
  have hp : (zrun p n start).map project = some z :=
    (run_project p n start).trans hz
  have hslot : (z.q,z.l.headD false) = (last.q,last.l.headD false) := by
    rcases he with ⟨hq,hl,hr⟩
    exact Prod.ext hq (sideHead hl)
  cases hv : zrun p n start with
  | none => simp [hv] at hp
  | some a =>
    have hproj : project a = z := by
      simpa only [hv,Option.map_some,Option.some.injEq] using hp
    refine ⟨embed a, ?_, ?_⟩
    · have hsound := zrun_sound p m hm n start a hv
      simpa only [start_embed] using hsound
    · rw [read_embed]
      change ((project a).q,(project a).l.headD false) = _
      rw [hproj]
      exact hslot

theorem reached (m : Machine) (hm : compatible table m) :
    ∃ c, BB6Coverage.run m 136333196 blank = some c ∧ readSlot c = (0,true) :=
  reachedFromReach table 136333196 last lastReached m hm
theorem rest (s : Slot) (h : s ≠ (0,true)) : ∃ mv, table s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hlt := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hc with hq|hq|hq|hq|hq|hq <;> subst q <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (h rfl)
theorem weighted : Cover (WeightedBound 136333202) table :=
  BB6.Agent3OneHoleFirstQuery.cover_of_uniform_first_query table (0,true)
    136333196 rest reached
theorem weighted_codes : Cover (WeightedBound 136333202)
    (fromCodes [7,24,11,7,13,3,14,17,5,20,18,20]) := weighted
def closingMachine : Machine := fun s => (table s).getD none
theorem closingMachine_compatible : compatible table closingMachine := by
  intro s v h
  change (table s).getD none = v
  rw [h]
  rfl
theorem closingMachine_missing : closingMachine (0,true) = none := rfl

theorem exact_halts : HaltsAfter closingMachine 136333196 := by
  obtain ⟨c,hc,hs⟩ := reached closingMachine closingMachine_compatible
  constructor
  · change (BB6Coverage.run closingMachine 136333196 blank).isSome = true
    rw [hc]
    rfl
  · change (BB6Coverage.run closingMachine 136333196 blank).bind (rawStep closingMachine) = none
    rw [hc]
    simp [rawStep,hs,closingMachine_missing]
#print axioms reached
#print axioms weighted_codes
#print axioms exact_halts
end BB6.Agent9OLF990Gap

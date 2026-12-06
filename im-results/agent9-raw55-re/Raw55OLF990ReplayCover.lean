import Raw55OLF990ReplayGenerated
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9OLF990Gap
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent24Raw45Pad BB6.Agent13BlankDelay
open BB6.Agent9Raw55OLF1LE990 (table)
def last : Z0 := ⟨0,true::true::true::(rep [true] 9++false::lbits finalLeft),rbits [2,5,1,6,1]⟩
theorem lastReached : Reach table 136333196 ⟨0,[],[]⟩ last := by
  have h := joinR entry (Trace.sound exact_trace)
  exact joinR h (exactReach (bad_sound finalLeft 9 [2,5,1,6,1]))
theorem reached (m : Machine) (hm : compatible table m) :
    ∃ c, BB6Coverage.run m 136333196 blank = some c ∧ readSlot c = (0,true) := by
  obtain ⟨z,hz,he⟩ := lastReached
  have hp : (zrun table 136333196 start).map project = some z :=
    (run_project table 136333196 start).trans hz
  have hslot : (z.q,z.l.headD false) = (0,true) := by
    rcases he with ⟨hq,hl,hr⟩
    exact Prod.ext hq (sideHead hl)
  cases hv : zrun table 136333196 start with
  | none => simp [hv] at hp
  | some a =>
    have hproj : project a = z := by
      simpa only [hv,Option.map_some,Option.some.injEq] using hp
    refine ⟨embed a, ?_, ?_⟩
    · have hsound := zrun_sound table m hm 136333196 start a hv
      simpa only [start_embed] using hsound
    · rw [read_embed]
      change ((project a).q,(project a).l.headD false) = _
      rw [hproj]
      exact hslot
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
theorem exact_halts : HaltsAfter closingMachine 136333196 := by
  obtain ⟨c,hc,hs⟩ := reached closingMachine closingMachine_compatible
  constructor
  · change (BB6Coverage.run closingMachine 136333196 blank).isSome = true
    rw [hc]
    rfl
  · change (BB6Coverage.run closingMachine 136333196 blank).bind (rawStep closingMachine) = none
    rw [hc]
    simp [rawStep,hs,closingMachine,table]
#print axioms reached
#print axioms weighted_codes
#print axioms exact_halts
end BB6.Agent9OLF990Gap

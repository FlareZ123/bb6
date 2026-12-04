import Raw55OLF1LE434Replay
import OneHoleFirstQuery

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF1LE434
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay

theorem table_match : table = fromCodes [7,24,11,17,13,3,14,17,0,20,18,6] := by
  funext s
  rcases s with ⟨q,b⟩
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have h := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hc with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem reachedFrom (p : PartialMachine) (n : Nat) (z : Z0)
    (h : run0 p n ⟨0,[],[]⟩ = some z) (m : Machine) (hm : compatible p m) :
    ∃ c, BB6Coverage.run m n blank = some c ∧ readSlot c = (z.q,z.l.headD false) := by
  have hp : (zrun p n start).map project = some z :=
    (run_project p n start).trans h
  cases hz : zrun p n start with
  | none => simp [hz] at hp
  | some a =>
    have hproj : project a = z := by
      simpa only [hz,Option.map_some,Option.some.injEq] using hp
    refine ⟨embed a, ?_, ?_⟩
    · have hsound := zrun_sound p m hm n start a hz
      simpa only [start_embed] using hsound
    · rw [read_embed]
      change ((project a).q,(project a).l.headD false) = _
      rw [hproj]

theorem reached (m : Machine) (hm : compatible table m) :
    ∃ c, BB6Coverage.run m 84192029983184723 blank = some c ∧ readSlot c = (0,true) :=
  reachedFrom table 84192029983184723 last lastReached m hm

theorem rest (s : Slot) (h : s ≠ (0,true)) : ∃ mv, table s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hlt := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hc with hq|hq|hq|hq|hq|hq <;> subst q <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (h rfl)

theorem weighted : Cover (WeightedBound 84192029983184729) table :=
  BB6.Agent3OneHoleFirstQuery.cover_of_uniform_first_query table (0,true)
    84192029983184723 rest reached

theorem weighted_codes : Cover (WeightedBound 84192029983184729)
    (fromCodes [7,24,11,17,13,3,14,17,0,20,18,6]) := by
  rw [←table_match]
  exact weighted

def closingMachine : Machine := fun s => (table s).getD none

theorem closingMachine_compatible : compatible table closingMachine := by
  intro s v h
  change (table s).getD none = v
  rw [h]
  rfl

theorem closingMachine_missing : closingMachine (0,true) = none := rfl

theorem closingHalts (n : Nat)
    (h : ∃ c, BB6Coverage.run closingMachine n blank = some c ∧ readSlot c = (0,true)) :
    HaltsAfter closingMachine n := by
  obtain ⟨c,hc,hs⟩ := h
  constructor
  · change (BB6Coverage.run closingMachine n blank).isSome = true
    rw [hc]
    rfl
  · change (BB6Coverage.run closingMachine n blank).bind (rawStep closingMachine) = none
    rw [hc]
    simp [rawStep,hs,closingMachine_missing]

theorem exact_halts : HaltsAfter closingMachine 84192029983184723 :=
  closingHalts _ (reached closingMachine closingMachine_compatible)

#print axioms reached
#print axioms weighted_codes
#print axioms exact_halts
end BB6.Agent9Raw55OLF1LE434

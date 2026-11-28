import Raw56LE0RAPartialAll
import Raw56LE0RAAllCounters

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster BB6.Agent1Raw56.LE0RAPartial
open BB6.Agent4Raw56LE0RA.AllCounters

/-- The exact fifteen literal tables proved by a framed counter invariant. -/
def counterTables : List PartialMachine := [R00.table,R01.table,R02.table,R03.table,R04.table,R05.table,R06.table,R07.table,R08.table,R09.table,R10.table,R11.table,R12.table,R13.table,R14.table]

theorem counter_never (q : PartialMachine) (hq : q ∈ counterTables)
    (m : Machine) (hm : compatible q m) : NeverHalts m := by
  simp only [counterTables,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R00.never m hm
  · exact R01.never m hm
  · exact R02.never m hm
  · exact R03.never m hm
  · exact R04.never m hm
  · exact R05.never m hm
  · exact R06.never m hm
  · exact R07.never m hm
  · exact R08.never m hm
  · exact R09.never m hm
  · exact R10.never m hm
  · exact R11.never m hm
  · exact R12.never m hm
  · exact R13.never m hm
  · exact R14.never m hm

theorem counter_root (q : PartialMachine) (hq : q ∈ counterTables) :
    q initialSlot = some (some ⟨true,true,1⟩) := by
  simp only [counterTables,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- All fifteen residual tables of the authenticated canonical parent are
covered by exact equality of all twelve state-symbol entries. -/
theorem residuals_covered :
    remaining15.all (fun e => counterTables.any (fun q => sameTable e.2 q)) = true := by
  decide

theorem complete (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 7014 m := by
  rcases sound15 m hm with hb | ⟨e,he,hq⟩
  · exact hb
  · have h := List.all_eq_true.mp residuals_covered e he
    obtain ⟨q,hqmem,heq⟩ := List.any_eq_true.mp h
    have hc : TNFQuotientCompatible q m := sameTable_sound heq ▸ hq
    exact quotientSafe (counter_root q hqmem)
      (fun m h => weighted_never 7014 m (counter_never q hqmem m h)) m hc

theorem cover : Cover (WeightedBound 7014) p :=
  Cover.leaf _ (fun m hm => complete m (compatible_quotient hm))

#print axioms counter_never
#print axioms residuals_covered
#print axioms complete
#print axioms cover
end BB6.Agent4Raw56LE0RA

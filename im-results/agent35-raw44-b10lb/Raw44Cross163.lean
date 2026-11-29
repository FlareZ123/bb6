import Raw44Cross163Phase0
import Raw44Cross163Phase1
import Raw44Cross163Phase2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6Coverage.Agent35.CrossingLeaf163
open BB6Coverage Agent35.CrossingHistory Agent35.CrossingRegular Agent35.ScanInvariant Agent35.CrossingPackedFrontier
theorem step0 (w : List Bool) (ha : Phase0.lang.ok (Phase0.lang.run 1 w) = true) :
    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ Phase1.lang.ok (Phase1.lang.run 1 (false::v)) = true :=
  phase_step table Phase0.lang Phase1.lang Phase0.es Phase0.hist 1 0 1 1
    Phase0.localValid (by rfl) (by rfl) Phase0.finals Phase0.zeroFinal Phase0.domains Phase0.images
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Phase0.padChecked
    Phase0.domainChecked (by decide +kernel) (by decide +kernel) (by decide +kernel) w ha
theorem step1 (w : List Bool) (ha : Phase1.lang.ok (Phase1.lang.run 1 w) = true) :
    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ Phase2.lang.ok (Phase2.lang.run 1 (false::v)) = true :=
  phase_step table Phase1.lang Phase2.lang Phase1.es Phase1.hist 1 0 1 1
    Phase1.localValid (by rfl) (by rfl) Phase1.finals Phase1.zeroFinal Phase1.domains Phase1.images
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Phase1.padChecked
    Phase1.domainChecked (by decide +kernel) (by decide +kernel) (by decide +kernel) w ha
theorem step2 (w : List Bool) (ha : Phase2.lang.ok (Phase2.lang.run 1 w) = true) :
    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ Phase0.lang.ok (Phase0.lang.run 1 (false::v)) = true :=
  phase_step table Phase2.lang Phase0.lang Phase2.es Phase2.hist 1 0 1 1
    Phase2.localValid (by rfl) (by rfl) Phase2.finals Phase2.zeroFinal Phase2.domains Phase2.images
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Phase2.padChecked
    Phase2.domainChecked (by decide +kernel) (by decide +kernel) (by decide +kernel) w ha
def lang (i : Nat) (w : List Bool) : Prop := match i with
  | 0 => Phase0.lang.ok (Phase0.lang.run 1 w) = true
  | 1 => Phase1.lang.ok (Phase1.lang.run 1 w) = true
  | 2 => Phase2.lang.ok (Phase2.lang.run 1 w) = true
  | _ => False

def nextPhase : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem closed (i : Nat) (w : List Bool) (ha : lang i w) :
    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ lang (nextPhase i) (false::v) := by
  have hi : i=0 ∨ i=1 ∨ i=2 := by
    by_contra hn
    have h3 : 3 ≤ i := by omega
    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
    exact ha
  rcases hi with rfl|rfl|rfl
  · exact step0 w ha
  · exact step1 w ha
  · exact step2 w ha
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_regular_crossings table lang nextPhase 0 7 [false,false,true,true,true]
    (by decide) (by decide +kernel) (by decide +kernel) closed m hm

#print axioms never

end BB6Coverage.Agent35.CrossingLeaf163

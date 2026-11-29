import F412Tree
import ZipAuditCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Late
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6.Agent26F412Tree BB6Coverage.Agent10ZipAudit
def p : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,2⟩)
    (0,true) (some ⟨false,true,3⟩))
    (1,true) (some ⟨true,true,2⟩))
    (5,false) (some ⟨true,true,0⟩)
/-- Exact 24,902 defined steps to the sole unresolved E1 row.
The ordinary completions have no halt row; the halt completion is bounded. -/
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m := by
  have hz : zipRead p 24902 = some (4,true) := by decide +kernel
  have h : (knownRun p 24902).map readSlot = some (4,true) :=
    (zipRead_eq p 24902).symm.trans hz
  cases hr : knownRun p 24902 with
  | none => simp [hr] at h
  | some c =>
    have hs : readSlot c = (4,true) := by simpa [hr] using h
    exact bounded_last_hole_at B p (4,true) 24902 (by omega)
      (by decide) (by decide) (restOK_sound (by decide))
      (by simp [hr]) (by simpa [hr] using hs)
#print axioms bound
end BB6.Agent26F412F1Late

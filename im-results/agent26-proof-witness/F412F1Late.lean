import F412Tree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Late
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6.Agent26F412Tree
def p : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,2⟩)
    (0,true) (some ⟨false,true,3⟩))
    (1,true) (some ⟨true,true,2⟩))
    (5,false) (some ⟨true,true,0⟩)
/-- Exact 24,902 defined steps to the sole unresolved E1 row.
The ordinary completions have no halt row; the halt completion is bounded. -/
theorem bound (B : Nat) (hB : 24908 ≤ B) :
    ∀ m, compatible p m → WeightedBound B m :=
  bounded_last_hole_at B p (4,true) 24902 (by omega)
    (by decide) (by decide) (restOK_sound (by decide))
    (by decide) (by decide)
#print axioms bound
end BB6.Agent26F412F1Late

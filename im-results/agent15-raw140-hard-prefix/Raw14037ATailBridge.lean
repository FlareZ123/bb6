import Raw14037Counter
import Raw14037ATailAffine
import Raw14037TwoBank

namespace Raw14037ATailBridge
open BB6BlockFAR Raw140Orbit Raw14037Counter Raw14042Counter
open Raw140Double (Reach)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- Parametric exceptional A-tail normalization; replaces the 943-exit replay. -/
theorem t11511_to_c31 (X : List Sym) :
    Reach base
      (G 15 (U 3 70 ++ X) [S 1, S 1, S 5, S 1, S 1])
      (G 25 (U 3 65 ++ X) [S 3, S 1]) := by
  exact ⟨2629, Raw14037ATailAffine.t11511_affine 15 65 X⟩

theorem t11511_to_twoBank :
    Reach base
      (G 15 (U 3 70 ++ [S 2]) [S 1, S 1, S 5, S 1, S 1])
      (boundary 1 false []
        (U 2 94 ++ T 11 ++ cword CTail.c32)) := by
  have h0 := t11511_to_c31 [S 2]
  have ht : turn 65 CTail.c31 = (10, CTail.c35221) := by decide
  have h1 := Raw14037Counter.iterate 65 25 0 CTail.c31 [S 2]
  have h1' :
      Reach base
        (G 25 (U 3 65 ++ [S 2]) [S 3, S 1])
        (G 90 [S 2] (T 10 ++ cword CTail.c35221)) := by
    rw [ht] at h1
    exact h1
  have h2 := Raw14037Counter.deplete 90 10 CTail.c35221
  have h2' :
      Reach base
        (G 90 [S 2] (T 10 ++ cword CTail.c35221))
        (boundary 1 false [] (U 2 94 ++ T 11 ++ cword CTail.c32)) := by
    exact h2
  exact Reach.trans h0 (Reach.trans h1' h2')

/-- The exact even-bank instance, replacing the 26,135-exit replay. -/
theorem twoBank94_to_h (X : List Sym) :
    Reach base
      (boundary 1 false [] (U 2 94 ++ X))
      (boundary 3 false (U 5 186) (S 2 :: X)) :=
  ⟨78405, Raw14037TwoBank.evenBank 46 X⟩

theorem t11511_to_dPhaseEntry :
    Reach base
      (G 15 (U 3 70 ++ [S 2]) [S 1, S 1, S 5, S 1, S 1])
      (boundary 3 false (U 5 186) (S 2 :: T 11 ++ cword CTail.c32)) := by
  exact Reach.trans t11511_to_twoBank (twoBank94_to_h (T 11 ++ cword CTail.c32))

#print axioms t11511_to_c31
#print axioms t11511_to_twoBank
#print axioms twoBank94_to_h
#print axioms t11511_to_dPhaseEntry
end Raw14037ATailBridge

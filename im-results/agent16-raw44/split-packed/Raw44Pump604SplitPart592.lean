import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h592 : Packed.run table [.steps 64] z592 = some ⟨z593,0,64⟩ := by decide +kernel
theorem r592 (n : Nat) : run0 table (0*n+64) (z592.eval n) = some (z593.eval n) :=
  Packed.run_sound table [.steps 64] h592 n

theorem h593 : Packed.run table [.steps 34] z593 = some ⟨z594,0,34⟩ := by decide +kernel
theorem r593 (n : Nat) : run0 table (0*n+34) (z593.eval n) = some (z594.eval n) :=
  Packed.run_sound table [.steps 34] h593 n

theorem h594 : Packed.run table [.left 1 90] z594 = some ⟨z595,90,0⟩ := by decide +kernel
theorem r594 (n : Nat) : run0 table (90*n+0) (z594.eval n) = some (z595.eval n) :=
  Packed.run_sound table [.left 1 90] h594 n

theorem h595 : Packed.run table [.steps 33] z595 = some ⟨z596,0,33⟩ := by decide +kernel
theorem r595 (n : Nat) : run0 table (0*n+33) (z595.eval n) = some (z596.eval n) :=
  Packed.run_sound table [.steps 33] h595 n

theorem h596 : Packed.run table [.left 0 266] z596 = some ⟨z597,266,0⟩ := by decide +kernel
theorem r596 (n : Nat) : run0 table (266*n+0) (z596.eval n) = some (z597.eval n) :=
  Packed.run_sound table [.left 0 266] h596 n

theorem h597 : Packed.run table [.steps 64] z597 = some ⟨z598,0,64⟩ := by decide +kernel
theorem r597 (n : Nat) : run0 table (0*n+64) (z597.eval n) = some (z598.eval n) :=
  Packed.run_sound table [.steps 64] h597 n

theorem h598 : Packed.run table [.steps 64] z598 = some ⟨z599,0,64⟩ := by decide +kernel
theorem r598 (n : Nat) : run0 table (0*n+64) (z598.eval n) = some (z599.eval n) :=
  Packed.run_sound table [.steps 64] h598 n

theorem h599 : Packed.run table [.steps 64] z599 = some ⟨z600,0,64⟩ := by decide +kernel
theorem r599 (n : Nat) : run0 table (0*n+64) (z599.eval n) = some (z600.eval n) :=
  Packed.run_sound table [.steps 64] h599 n

theorem h600 : Packed.run table [.steps 58] z600 = some ⟨z601,0,58⟩ := by decide +kernel
theorem r600 (n : Nat) : run0 table (0*n+58) (z600.eval n) = some (z601.eval n) :=
  Packed.run_sound table [.steps 58] h600 n

theorem h601 : Packed.run table [.steps 64] z601 = some ⟨z602,0,64⟩ := by decide +kernel
theorem r601 (n : Nat) : run0 table (0*n+64) (z601.eval n) = some (z602.eval n) :=
  Packed.run_sound table [.steps 64] h601 n

theorem h602 : Packed.run table [.steps 64] z602 = some ⟨z603,0,64⟩ := by decide +kernel
theorem r602 (n : Nat) : run0 table (0*n+64) (z602.eval n) = some (z603.eval n) :=
  Packed.run_sound table [.steps 64] h602 n

theorem h603 : Packed.run table [.steps 63] z603 = some ⟨z604,0,63⟩ := by decide +kernel
theorem r603 (n : Nat) : run0 table (0*n+63) (z603.eval n) = some (z604.eval n) :=
  Packed.run_sound table [.steps 63] h603 n

theorem h604 : Packed.run table [.right 1 182] z604 = some ⟨z605,182,0⟩ := by decide +kernel
theorem r604 (n : Nat) : run0 table (182*n+0) (z604.eval n) = some (z605.eval n) :=
  Packed.run_sound table [.right 1 182] h604 n

theorem h605 : Packed.run table [.steps 23] z605 = some ⟨z606,0,23⟩ := by decide +kernel
theorem r605 (n : Nat) : run0 table (0*n+23) (z605.eval n) = some (z606.eval n) :=
  Packed.run_sound table [.steps 23] h605 n

theorem h606 : Packed.run table [.right 1 50] z606 = some ⟨z607,50,0⟩ := by decide +kernel
theorem r606 (n : Nat) : run0 table (50*n+0) (z606.eval n) = some (z607.eval n) :=
  Packed.run_sound table [.right 1 50] h606 n

theorem h607 : Packed.run table [.steps 64] z607 = some ⟨z608,0,64⟩ := by decide +kernel
theorem r607 (n : Nat) : run0 table (0*n+64) (z607.eval n) = some (z608.eval n) :=
  Packed.run_sound table [.steps 64] h607 n

theorem part592 (n : Nat) : run0 table (588*n+659) (z592.eval n) = some (z608.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r592 n) (r593 n)) (affineJoin (r594 n) (r595 n))) (affineJoin (affineJoin (r596 n) (r597 n)) (affineJoin (r598 n) (r599 n)))) (affineJoin (affineJoin (affineJoin (r600 n) (r601 n)) (affineJoin (r602 n) (r603 n))) (affineJoin (affineJoin (r604 n) (r605 n)) (affineJoin (r606 n) (r607 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h640 : Packed.run table [.steps 58] z640 = some ⟨z641,0,58⟩ := by decide +kernel
theorem r640 (n : Nat) : run0 table (0*n+58) (z640.eval n) = some (z641.eval n) :=
  Packed.run_sound table [.steps 58] h640 n

theorem h641 : Packed.run table [.steps 64] z641 = some ⟨z642,0,64⟩ := by decide +kernel
theorem r641 (n : Nat) : run0 table (0*n+64) (z641.eval n) = some (z642.eval n) :=
  Packed.run_sound table [.steps 64] h641 n

theorem h642 : Packed.run table [.steps 64] z642 = some ⟨z643,0,64⟩ := by decide +kernel
theorem r642 (n : Nat) : run0 table (0*n+64) (z642.eval n) = some (z643.eval n) :=
  Packed.run_sound table [.steps 64] h642 n

theorem h643 : Packed.run table [.steps 64] z643 = some ⟨z644,0,64⟩ := by decide +kernel
theorem r643 (n : Nat) : run0 table (0*n+64) (z643.eval n) = some (z644.eval n) :=
  Packed.run_sound table [.steps 64] h643 n

theorem h644 : Packed.run table [.steps 58] z644 = some ⟨z645,0,58⟩ := by decide +kernel
theorem r644 (n : Nat) : run0 table (0*n+58) (z644.eval n) = some (z645.eval n) :=
  Packed.run_sound table [.steps 58] h644 n

theorem h645 : Packed.run table [.steps 64] z645 = some ⟨z646,0,64⟩ := by decide +kernel
theorem r645 (n : Nat) : run0 table (0*n+64) (z645.eval n) = some (z646.eval n) :=
  Packed.run_sound table [.steps 64] h645 n

theorem h646 : Packed.run table [.steps 14] z646 = some ⟨z647,0,14⟩ := by decide +kernel
theorem r646 (n : Nat) : run0 table (0*n+14) (z646.eval n) = some (z647.eval n) :=
  Packed.run_sound table [.steps 14] h646 n

theorem h647 : Packed.run table [.left 0 405] z647 = some ⟨z648,405,0⟩ := by decide +kernel
theorem r647 (n : Nat) : run0 table (405*n+0) (z647.eval n) = some (z648.eval n) :=
  Packed.run_sound table [.left 0 405] h647 n

theorem h648 : Packed.run table [.steps 64] z648 = some ⟨z649,0,64⟩ := by decide +kernel
theorem r648 (n : Nat) : run0 table (0*n+64) (z648.eval n) = some (z649.eval n) :=
  Packed.run_sound table [.steps 64] h648 n

theorem h649 : Packed.run table [.steps 64] z649 = some ⟨z650,0,64⟩ := by decide +kernel
theorem r649 (n : Nat) : run0 table (0*n+64) (z649.eval n) = some (z650.eval n) :=
  Packed.run_sound table [.steps 64] h649 n

theorem h650 : Packed.run table [.steps 35] z650 = some ⟨z651,0,35⟩ := by decide +kernel
theorem r650 (n : Nat) : run0 table (0*n+35) (z650.eval n) = some (z651.eval n) :=
  Packed.run_sound table [.steps 35] h650 n

theorem h651 : Packed.run table [.right 2 255] z651 = some ⟨z652,255,0⟩ := by decide +kernel
theorem r651 (n : Nat) : run0 table (255*n+0) (z651.eval n) = some (z652.eval n) :=
  Packed.run_sound table [.right 2 255] h651 n

theorem h652 : Packed.run table [.steps 64] z652 = some ⟨z653,0,64⟩ := by decide +kernel
theorem r652 (n : Nat) : run0 table (0*n+64) (z652.eval n) = some (z653.eval n) :=
  Packed.run_sound table [.steps 64] h652 n

theorem h653 : Packed.run table [.steps 64] z653 = some ⟨z654,0,64⟩ := by decide +kernel
theorem r653 (n : Nat) : run0 table (0*n+64) (z653.eval n) = some (z654.eval n) :=
  Packed.run_sound table [.steps 64] h653 n

theorem h654 : Packed.run table [.steps 64] z654 = some ⟨z655,0,64⟩ := by decide +kernel
theorem r654 (n : Nat) : run0 table (0*n+64) (z654.eval n) = some (z655.eval n) :=
  Packed.run_sound table [.steps 64] h654 n

theorem h655 : Packed.run table [.steps 58] z655 = some ⟨z656,0,58⟩ := by decide +kernel
theorem r655 (n : Nat) : run0 table (0*n+58) (z655.eval n) = some (z656.eval n) :=
  Packed.run_sound table [.steps 58] h655 n

theorem part640 (n : Nat) : run0 table (660*n+799) (z640.eval n) = some (z656.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r640 n) (r641 n)) (affineJoin (r642 n) (r643 n))) (affineJoin (affineJoin (r644 n) (r645 n)) (affineJoin (r646 n) (r647 n)))) (affineJoin (affineJoin (affineJoin (r648 n) (r649 n)) (affineJoin (r650 n) (r651 n))) (affineJoin (affineJoin (r652 n) (r653 n)) (affineJoin (r654 n) (r655 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

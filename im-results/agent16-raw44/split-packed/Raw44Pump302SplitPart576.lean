import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h576 : Packed.run table [.steps 64] z576 = some ⟨z577,0,64⟩ := by decide +kernel
theorem r576 (n : Nat) : run0 table (0*n+64) (z576.eval n) = some (z577.eval n) :=
  Packed.run_sound table [.steps 64] h576 n

theorem h577 : Packed.run table [.steps 37] z577 = some ⟨z578,0,37⟩ := by decide +kernel
theorem r577 (n : Nat) : run0 table (0*n+37) (z577.eval n) = some (z578.eval n) :=
  Packed.run_sound table [.steps 37] h577 n

theorem h578 : Packed.run table [.right 1 255] z578 = some ⟨z579,255,0⟩ := by decide +kernel
theorem r578 (n : Nat) : run0 table (255*n+0) (z578.eval n) = some (z579.eval n) :=
  Packed.run_sound table [.right 1 255] h578 n

theorem h579 : Packed.run table [.steps 64] z579 = some ⟨z580,0,64⟩ := by decide +kernel
theorem r579 (n : Nat) : run0 table (0*n+64) (z579.eval n) = some (z580.eval n) :=
  Packed.run_sound table [.steps 64] h579 n

theorem h580 : Packed.run table [.steps 64] z580 = some ⟨z581,0,64⟩ := by decide +kernel
theorem r580 (n : Nat) : run0 table (0*n+64) (z580.eval n) = some (z581.eval n) :=
  Packed.run_sound table [.steps 64] h580 n

theorem h581 : Packed.run table [.steps 64] z581 = some ⟨z582,0,64⟩ := by decide +kernel
theorem r581 (n : Nat) : run0 table (0*n+64) (z581.eval n) = some (z582.eval n) :=
  Packed.run_sound table [.steps 64] h581 n

theorem h582 : Packed.run table [.steps 58] z582 = some ⟨z583,0,58⟩ := by decide +kernel
theorem r582 (n : Nat) : run0 table (0*n+58) (z582.eval n) = some (z583.eval n) :=
  Packed.run_sound table [.steps 58] h582 n

theorem h583 : Packed.run table [.steps 64] z583 = some ⟨z584,0,64⟩ := by decide +kernel
theorem r583 (n : Nat) : run0 table (0*n+64) (z583.eval n) = some (z584.eval n) :=
  Packed.run_sound table [.steps 64] h583 n

theorem h584 : Packed.run table [.steps 64] z584 = some ⟨z585,0,64⟩ := by decide +kernel
theorem r584 (n : Nat) : run0 table (0*n+64) (z584.eval n) = some (z585.eval n) :=
  Packed.run_sound table [.steps 64] h584 n

theorem h585 : Packed.run table [.steps 64] z585 = some ⟨z586,0,64⟩ := by decide +kernel
theorem r585 (n : Nat) : run0 table (0*n+64) (z585.eval n) = some (z586.eval n) :=
  Packed.run_sound table [.steps 64] h585 n

theorem h586 : Packed.run table [.steps 58] z586 = some ⟨z587,0,58⟩ := by decide +kernel
theorem r586 (n : Nat) : run0 table (0*n+58) (z586.eval n) = some (z587.eval n) :=
  Packed.run_sound table [.steps 58] h586 n

theorem h587 : Packed.run table [.steps 64] z587 = some ⟨z588,0,64⟩ := by decide +kernel
theorem r587 (n : Nat) : run0 table (0*n+64) (z587.eval n) = some (z588.eval n) :=
  Packed.run_sound table [.steps 64] h587 n

theorem h588 : Packed.run table [.steps 64] z588 = some ⟨z589,0,64⟩ := by decide +kernel
theorem r588 (n : Nat) : run0 table (0*n+64) (z588.eval n) = some (z589.eval n) :=
  Packed.run_sound table [.steps 64] h588 n

theorem h589 : Packed.run table [.steps 28] z589 = some ⟨z590,0,28⟩ := by decide +kernel
theorem r589 (n : Nat) : run0 table (0*n+28) (z589.eval n) = some (z590.eval n) :=
  Packed.run_sound table [.steps 28] h589 n

theorem h590 : Packed.run table [.left 0 405] z590 = some ⟨z591,405,0⟩ := by decide +kernel
theorem r590 (n : Nat) : run0 table (405*n+0) (z590.eval n) = some (z591.eval n) :=
  Packed.run_sound table [.left 0 405] h590 n

theorem h591 : Packed.run table [.steps 64] z591 = some ⟨z592,0,64⟩ := by decide +kernel
theorem r591 (n : Nat) : run0 table (0*n+64) (z591.eval n) = some (z592.eval n) :=
  Packed.run_sound table [.steps 64] h591 n

theorem part576 (n : Nat) : run0 table (660*n+821) (z576.eval n) = some (z592.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r576 n) (r577 n)) (affineJoin (r578 n) (r579 n))) (affineJoin (affineJoin (r580 n) (r581 n)) (affineJoin (r582 n) (r583 n)))) (affineJoin (affineJoin (affineJoin (r584 n) (r585 n)) (affineJoin (r586 n) (r587 n))) (affineJoin (affineJoin (r588 n) (r589 n)) (affineJoin (r590 n) (r591 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

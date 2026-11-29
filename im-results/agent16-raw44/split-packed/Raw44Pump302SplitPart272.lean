import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h272 : Packed.run table [.steps 64] z272 = some ⟨z273,0,64⟩ := by decide +kernel
theorem r272 (n : Nat) : run0 table (0*n+64) (z272.eval n) = some (z273.eval n) :=
  Packed.run_sound table [.steps 64] h272 n

theorem h273 : Packed.run table [.steps 58] z273 = some ⟨z274,0,58⟩ := by decide +kernel
theorem r273 (n : Nat) : run0 table (0*n+58) (z273.eval n) = some (z274.eval n) :=
  Packed.run_sound table [.steps 58] h273 n

theorem h274 : Packed.run table [.steps 64] z274 = some ⟨z275,0,64⟩ := by decide +kernel
theorem r274 (n : Nat) : run0 table (0*n+64) (z274.eval n) = some (z275.eval n) :=
  Packed.run_sound table [.steps 64] h274 n

theorem h275 : Packed.run table [.steps 5] z275 = some ⟨z276,0,5⟩ := by decide +kernel
theorem r275 (n : Nat) : run0 table (0*n+5) (z275.eval n) = some (z276.eval n) :=
  Packed.run_sound table [.steps 5] h275 n

theorem h276 : Packed.run table [.left 0 405] z276 = some ⟨z277,405,0⟩ := by decide +kernel
theorem r276 (n : Nat) : run0 table (405*n+0) (z276.eval n) = some (z277.eval n) :=
  Packed.run_sound table [.left 0 405] h276 n

theorem h277 : Packed.run table [.steps 64] z277 = some ⟨z278,0,64⟩ := by decide +kernel
theorem r277 (n : Nat) : run0 table (0*n+64) (z277.eval n) = some (z278.eval n) :=
  Packed.run_sound table [.steps 64] h277 n

theorem h278 : Packed.run table [.steps 64] z278 = some ⟨z279,0,64⟩ := by decide +kernel
theorem r278 (n : Nat) : run0 table (0*n+64) (z278.eval n) = some (z279.eval n) :=
  Packed.run_sound table [.steps 64] h278 n

theorem h279 : Packed.run table [.steps 37] z279 = some ⟨z280,0,37⟩ := by decide +kernel
theorem r279 (n : Nat) : run0 table (0*n+37) (z279.eval n) = some (z280.eval n) :=
  Packed.run_sound table [.steps 37] h279 n

theorem h280 : Packed.run table [.right 1 255] z280 = some ⟨z281,255,0⟩ := by decide +kernel
theorem r280 (n : Nat) : run0 table (255*n+0) (z280.eval n) = some (z281.eval n) :=
  Packed.run_sound table [.right 1 255] h280 n

theorem h281 : Packed.run table [.steps 64] z281 = some ⟨z282,0,64⟩ := by decide +kernel
theorem r281 (n : Nat) : run0 table (0*n+64) (z281.eval n) = some (z282.eval n) :=
  Packed.run_sound table [.steps 64] h281 n

theorem h282 : Packed.run table [.steps 64] z282 = some ⟨z283,0,64⟩ := by decide +kernel
theorem r282 (n : Nat) : run0 table (0*n+64) (z282.eval n) = some (z283.eval n) :=
  Packed.run_sound table [.steps 64] h282 n

theorem h283 : Packed.run table [.steps 64] z283 = some ⟨z284,0,64⟩ := by decide +kernel
theorem r283 (n : Nat) : run0 table (0*n+64) (z283.eval n) = some (z284.eval n) :=
  Packed.run_sound table [.steps 64] h283 n

theorem h284 : Packed.run table [.steps 58] z284 = some ⟨z285,0,58⟩ := by decide +kernel
theorem r284 (n : Nat) : run0 table (0*n+58) (z284.eval n) = some (z285.eval n) :=
  Packed.run_sound table [.steps 58] h284 n

theorem h285 : Packed.run table [.steps 64] z285 = some ⟨z286,0,64⟩ := by decide +kernel
theorem r285 (n : Nat) : run0 table (0*n+64) (z285.eval n) = some (z286.eval n) :=
  Packed.run_sound table [.steps 64] h285 n

theorem h286 : Packed.run table [.steps 6] z286 = some ⟨z287,0,6⟩ := by decide +kernel
theorem r286 (n : Nat) : run0 table (0*n+6) (z286.eval n) = some (z287.eval n) :=
  Packed.run_sound table [.steps 6] h286 n

theorem h287 : Packed.run table [.left 0 405] z287 = some ⟨z288,405,0⟩ := by decide +kernel
theorem r287 (n : Nat) : run0 table (405*n+0) (z287.eval n) = some (z288.eval n) :=
  Packed.run_sound table [.left 0 405] h287 n

theorem part272 (n : Nat) : run0 table (1065*n+676) (z272.eval n) = some (z288.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r272 n) (r273 n)) (affineJoin (r274 n) (r275 n))) (affineJoin (affineJoin (r276 n) (r277 n)) (affineJoin (r278 n) (r279 n)))) (affineJoin (affineJoin (affineJoin (r280 n) (r281 n)) (affineJoin (r282 n) (r283 n))) (affineJoin (affineJoin (r284 n) (r285 n)) (affineJoin (r286 n) (r287 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

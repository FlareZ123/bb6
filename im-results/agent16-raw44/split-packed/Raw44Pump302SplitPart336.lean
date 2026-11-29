import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h336 : Packed.run table [.steps 35] z336 = some ⟨z337,0,35⟩ := by decide +kernel
theorem r336 (n : Nat) : run0 table (0*n+35) (z336.eval n) = some (z337.eval n) :=
  Packed.run_sound table [.steps 35] h336 n

theorem h337 : Packed.run table [.right 2 255] z337 = some ⟨z338,255,0⟩ := by decide +kernel
theorem r337 (n : Nat) : run0 table (255*n+0) (z337.eval n) = some (z338.eval n) :=
  Packed.run_sound table [.right 2 255] h337 n

theorem h338 : Packed.run table [.steps 64] z338 = some ⟨z339,0,64⟩ := by decide +kernel
theorem r338 (n : Nat) : run0 table (0*n+64) (z338.eval n) = some (z339.eval n) :=
  Packed.run_sound table [.steps 64] h338 n

theorem h339 : Packed.run table [.steps 64] z339 = some ⟨z340,0,64⟩ := by decide +kernel
theorem r339 (n : Nat) : run0 table (0*n+64) (z339.eval n) = some (z340.eval n) :=
  Packed.run_sound table [.steps 64] h339 n

theorem h340 : Packed.run table [.steps 64] z340 = some ⟨z341,0,64⟩ := by decide +kernel
theorem r340 (n : Nat) : run0 table (0*n+64) (z340.eval n) = some (z341.eval n) :=
  Packed.run_sound table [.steps 64] h340 n

theorem h341 : Packed.run table [.steps 58] z341 = some ⟨z342,0,58⟩ := by decide +kernel
theorem r341 (n : Nat) : run0 table (0*n+58) (z341.eval n) = some (z342.eval n) :=
  Packed.run_sound table [.steps 58] h341 n

theorem h342 : Packed.run table [.steps 64] z342 = some ⟨z343,0,64⟩ := by decide +kernel
theorem r342 (n : Nat) : run0 table (0*n+64) (z342.eval n) = some (z343.eval n) :=
  Packed.run_sound table [.steps 64] h342 n

theorem h343 : Packed.run table [.steps 64] z343 = some ⟨z344,0,64⟩ := by decide +kernel
theorem r343 (n : Nat) : run0 table (0*n+64) (z343.eval n) = some (z344.eval n) :=
  Packed.run_sound table [.steps 64] h343 n

theorem h344 : Packed.run table [.steps 64] z344 = some ⟨z345,0,64⟩ := by decide +kernel
theorem r344 (n : Nat) : run0 table (0*n+64) (z344.eval n) = some (z345.eval n) :=
  Packed.run_sound table [.steps 64] h344 n

theorem h345 : Packed.run table [.steps 13] z345 = some ⟨z346,0,13⟩ := by decide +kernel
theorem r345 (n : Nat) : run0 table (0*n+13) (z345.eval n) = some (z346.eval n) :=
  Packed.run_sound table [.steps 13] h345 n

theorem h346 : Packed.run table [.left 0 405] z346 = some ⟨z347,405,0⟩ := by decide +kernel
theorem r346 (n : Nat) : run0 table (405*n+0) (z346.eval n) = some (z347.eval n) :=
  Packed.run_sound table [.left 0 405] h346 n

theorem h347 : Packed.run table [.steps 64] z347 = some ⟨z348,0,64⟩ := by decide +kernel
theorem r347 (n : Nat) : run0 table (0*n+64) (z347.eval n) = some (z348.eval n) :=
  Packed.run_sound table [.steps 64] h347 n

theorem h348 : Packed.run table [.steps 64] z348 = some ⟨z349,0,64⟩ := by decide +kernel
theorem r348 (n : Nat) : run0 table (0*n+64) (z348.eval n) = some (z349.eval n) :=
  Packed.run_sound table [.steps 64] h348 n

theorem h349 : Packed.run table [.steps 37] z349 = some ⟨z350,0,37⟩ := by decide +kernel
theorem r349 (n : Nat) : run0 table (0*n+37) (z349.eval n) = some (z350.eval n) :=
  Packed.run_sound table [.steps 37] h349 n

theorem h350 : Packed.run table [.right 1 255] z350 = some ⟨z351,255,0⟩ := by decide +kernel
theorem r350 (n : Nat) : run0 table (255*n+0) (z350.eval n) = some (z351.eval n) :=
  Packed.run_sound table [.right 1 255] h350 n

theorem h351 : Packed.run table [.steps 64] z351 = some ⟨z352,0,64⟩ := by decide +kernel
theorem r351 (n : Nat) : run0 table (0*n+64) (z351.eval n) = some (z352.eval n) :=
  Packed.run_sound table [.steps 64] h351 n

theorem part336 (n : Nat) : run0 table (915*n+719) (z336.eval n) = some (z352.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r336 n) (r337 n)) (affineJoin (r338 n) (r339 n))) (affineJoin (affineJoin (r340 n) (r341 n)) (affineJoin (r342 n) (r343 n)))) (affineJoin (affineJoin (affineJoin (r344 n) (r345 n)) (affineJoin (r346 n) (r347 n))) (affineJoin (affineJoin (r348 n) (r349 n)) (affineJoin (r350 n) (r351 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h480 : Packed.run table [.steps 64] z480 = some ⟨z481,0,64⟩ := by decide +kernel
theorem r480 (n : Nat) : run0 table (0*n+64) (z480.eval n) = some (z481.eval n) :=
  Packed.run_sound table [.steps 64] h480 n

theorem h481 : Packed.run table [.steps 64] z481 = some ⟨z482,0,64⟩ := by decide +kernel
theorem r481 (n : Nat) : run0 table (0*n+64) (z481.eval n) = some (z482.eval n) :=
  Packed.run_sound table [.steps 64] h481 n

theorem h482 : Packed.run table [.steps 35] z482 = some ⟨z483,0,35⟩ := by decide +kernel
theorem r482 (n : Nat) : run0 table (0*n+35) (z482.eval n) = some (z483.eval n) :=
  Packed.run_sound table [.steps 35] h482 n

theorem h483 : Packed.run table [.right 2 255] z483 = some ⟨z484,255,0⟩ := by decide +kernel
theorem r483 (n : Nat) : run0 table (255*n+0) (z483.eval n) = some (z484.eval n) :=
  Packed.run_sound table [.right 2 255] h483 n

theorem h484 : Packed.run table [.steps 64] z484 = some ⟨z485,0,64⟩ := by decide +kernel
theorem r484 (n : Nat) : run0 table (0*n+64) (z484.eval n) = some (z485.eval n) :=
  Packed.run_sound table [.steps 64] h484 n

theorem h485 : Packed.run table [.steps 64] z485 = some ⟨z486,0,64⟩ := by decide +kernel
theorem r485 (n : Nat) : run0 table (0*n+64) (z485.eval n) = some (z486.eval n) :=
  Packed.run_sound table [.steps 64] h485 n

theorem h486 : Packed.run table [.steps 64] z486 = some ⟨z487,0,64⟩ := by decide +kernel
theorem r486 (n : Nat) : run0 table (0*n+64) (z486.eval n) = some (z487.eval n) :=
  Packed.run_sound table [.steps 64] h486 n

theorem h487 : Packed.run table [.steps 58] z487 = some ⟨z488,0,58⟩ := by decide +kernel
theorem r487 (n : Nat) : run0 table (0*n+58) (z487.eval n) = some (z488.eval n) :=
  Packed.run_sound table [.steps 58] h487 n

theorem h488 : Packed.run table [.steps 64] z488 = some ⟨z489,0,64⟩ := by decide +kernel
theorem r488 (n : Nat) : run0 table (0*n+64) (z488.eval n) = some (z489.eval n) :=
  Packed.run_sound table [.steps 64] h488 n

theorem h489 : Packed.run table [.steps 64] z489 = some ⟨z490,0,64⟩ := by decide +kernel
theorem r489 (n : Nat) : run0 table (0*n+64) (z489.eval n) = some (z490.eval n) :=
  Packed.run_sound table [.steps 64] h489 n

theorem h490 : Packed.run table [.steps 64] z490 = some ⟨z491,0,64⟩ := by decide +kernel
theorem r490 (n : Nat) : run0 table (0*n+64) (z490.eval n) = some (z491.eval n) :=
  Packed.run_sound table [.steps 64] h490 n

theorem h491 : Packed.run table [.steps 58] z491 = some ⟨z492,0,58⟩ := by decide +kernel
theorem r491 (n : Nat) : run0 table (0*n+58) (z491.eval n) = some (z492.eval n) :=
  Packed.run_sound table [.steps 58] h491 n

theorem h492 : Packed.run table [.steps 64] z492 = some ⟨z493,0,64⟩ := by decide +kernel
theorem r492 (n : Nat) : run0 table (0*n+64) (z492.eval n) = some (z493.eval n) :=
  Packed.run_sound table [.steps 64] h492 n

theorem h493 : Packed.run table [.steps 13] z493 = some ⟨z494,0,13⟩ := by decide +kernel
theorem r493 (n : Nat) : run0 table (0*n+13) (z493.eval n) = some (z494.eval n) :=
  Packed.run_sound table [.steps 13] h493 n

theorem h494 : Packed.run table [.left 0 405] z494 = some ⟨z495,405,0⟩ := by decide +kernel
theorem r494 (n : Nat) : run0 table (405*n+0) (z494.eval n) = some (z495.eval n) :=
  Packed.run_sound table [.left 0 405] h494 n

theorem h495 : Packed.run table [.steps 64] z495 = some ⟨z496,0,64⟩ := by decide +kernel
theorem r495 (n : Nat) : run0 table (0*n+64) (z495.eval n) = some (z496.eval n) :=
  Packed.run_sound table [.steps 64] h495 n

theorem part480 (n : Nat) : run0 table (660*n+804) (z480.eval n) = some (z496.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r480 n) (r481 n)) (affineJoin (r482 n) (r483 n))) (affineJoin (affineJoin (r484 n) (r485 n)) (affineJoin (r486 n) (r487 n)))) (affineJoin (affineJoin (affineJoin (r488 n) (r489 n)) (affineJoin (r490 n) (r491 n))) (affineJoin (affineJoin (r492 n) (r493 n)) (affineJoin (r494 n) (r495 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

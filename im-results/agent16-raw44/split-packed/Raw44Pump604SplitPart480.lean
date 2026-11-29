import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h480 : Packed.run table [.steps 33] z480 = some ⟨z481,0,33⟩ := by decide +kernel
theorem r480 (n : Nat) : run0 table (0*n+33) (z480.eval n) = some (z481.eval n) :=
  Packed.run_sound table [.steps 33] h480 n

theorem h481 : Packed.run table [.left 0 266] z481 = some ⟨z482,266,0⟩ := by decide +kernel
theorem r481 (n : Nat) : run0 table (266*n+0) (z481.eval n) = some (z482.eval n) :=
  Packed.run_sound table [.left 0 266] h481 n

theorem h482 : Packed.run table [.steps 64] z482 = some ⟨z483,0,64⟩ := by decide +kernel
theorem r482 (n : Nat) : run0 table (0*n+64) (z482.eval n) = some (z483.eval n) :=
  Packed.run_sound table [.steps 64] h482 n

theorem h483 : Packed.run table [.steps 64] z483 = some ⟨z484,0,64⟩ := by decide +kernel
theorem r483 (n : Nat) : run0 table (0*n+64) (z483.eval n) = some (z484.eval n) :=
  Packed.run_sound table [.steps 64] h483 n

theorem h484 : Packed.run table [.steps 64] z484 = some ⟨z485,0,64⟩ := by decide +kernel
theorem r484 (n : Nat) : run0 table (0*n+64) (z484.eval n) = some (z485.eval n) :=
  Packed.run_sound table [.steps 64] h484 n

theorem h485 : Packed.run table [.steps 58] z485 = some ⟨z486,0,58⟩ := by decide +kernel
theorem r485 (n : Nat) : run0 table (0*n+58) (z485.eval n) = some (z486.eval n) :=
  Packed.run_sound table [.steps 58] h485 n

theorem h486 : Packed.run table [.steps 64] z486 = some ⟨z487,0,64⟩ := by decide +kernel
theorem r486 (n : Nat) : run0 table (0*n+64) (z486.eval n) = some (z487.eval n) :=
  Packed.run_sound table [.steps 64] h486 n

theorem h487 : Packed.run table [.steps 23] z487 = some ⟨z488,0,23⟩ := by decide +kernel
theorem r487 (n : Nat) : run0 table (0*n+23) (z487.eval n) = some (z488.eval n) :=
  Packed.run_sound table [.steps 23] h487 n

theorem h488 : Packed.run table [.right 1 182] z488 = some ⟨z489,182,0⟩ := by decide +kernel
theorem r488 (n : Nat) : run0 table (182*n+0) (z488.eval n) = some (z489.eval n) :=
  Packed.run_sound table [.right 1 182] h488 n

theorem h489 : Packed.run table [.steps 23] z489 = some ⟨z490,0,23⟩ := by decide +kernel
theorem r489 (n : Nat) : run0 table (0*n+23) (z489.eval n) = some (z490.eval n) :=
  Packed.run_sound table [.steps 23] h489 n

theorem h490 : Packed.run table [.right 1 50] z490 = some ⟨z491,50,0⟩ := by decide +kernel
theorem r490 (n : Nat) : run0 table (50*n+0) (z490.eval n) = some (z491.eval n) :=
  Packed.run_sound table [.right 1 50] h490 n

theorem h491 : Packed.run table [.steps 64] z491 = some ⟨z492,0,64⟩ := by decide +kernel
theorem r491 (n : Nat) : run0 table (0*n+64) (z491.eval n) = some (z492.eval n) :=
  Packed.run_sound table [.steps 64] h491 n

theorem h492 : Packed.run table [.steps 38] z492 = some ⟨z493,0,38⟩ := by decide +kernel
theorem r492 (n : Nat) : run0 table (0*n+38) (z492.eval n) = some (z493.eval n) :=
  Packed.run_sound table [.steps 38] h492 n

theorem h493 : Packed.run table [.left 1 90] z493 = some ⟨z494,90,0⟩ := by decide +kernel
theorem r493 (n : Nat) : run0 table (90*n+0) (z493.eval n) = some (z494.eval n) :=
  Packed.run_sound table [.left 1 90] h493 n

theorem h494 : Packed.run table [.steps 33] z494 = some ⟨z495,0,33⟩ := by decide +kernel
theorem r494 (n : Nat) : run0 table (0*n+33) (z494.eval n) = some (z495.eval n) :=
  Packed.run_sound table [.steps 33] h494 n

theorem h495 : Packed.run table [.left 0 266] z495 = some ⟨z496,266,0⟩ := by decide +kernel
theorem r495 (n : Nat) : run0 table (266*n+0) (z495.eval n) = some (z496.eval n) :=
  Packed.run_sound table [.left 0 266] h495 n

theorem part480 (n : Nat) : run0 table (854*n+528) (z480.eval n) = some (z496.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r480 n) (r481 n)) (affineJoin (r482 n) (r483 n))) (affineJoin (affineJoin (r484 n) (r485 n)) (affineJoin (r486 n) (r487 n)))) (affineJoin (affineJoin (affineJoin (r488 n) (r489 n)) (affineJoin (r490 n) (r491 n))) (affineJoin (affineJoin (r492 n) (r493 n)) (affineJoin (r494 n) (r495 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

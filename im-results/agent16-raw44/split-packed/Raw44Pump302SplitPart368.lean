import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h368 : Packed.run table [.left 0 405] z368 = some ⟨z369,405,0⟩ := by decide +kernel
theorem r368 (n : Nat) : run0 table (405*n+0) (z368.eval n) = some (z369.eval n) :=
  Packed.run_sound table [.left 0 405] h368 n

theorem h369 : Packed.run table [.steps 64] z369 = some ⟨z370,0,64⟩ := by decide +kernel
theorem r369 (n : Nat) : run0 table (0*n+64) (z369.eval n) = some (z370.eval n) :=
  Packed.run_sound table [.steps 64] h369 n

theorem h370 : Packed.run table [.steps 64] z370 = some ⟨z371,0,64⟩ := by decide +kernel
theorem r370 (n : Nat) : run0 table (0*n+64) (z370.eval n) = some (z371.eval n) :=
  Packed.run_sound table [.steps 64] h370 n

theorem h371 : Packed.run table [.steps 37] z371 = some ⟨z372,0,37⟩ := by decide +kernel
theorem r371 (n : Nat) : run0 table (0*n+37) (z371.eval n) = some (z372.eval n) :=
  Packed.run_sound table [.steps 37] h371 n

theorem h372 : Packed.run table [.right 1 255] z372 = some ⟨z373,255,0⟩ := by decide +kernel
theorem r372 (n : Nat) : run0 table (255*n+0) (z372.eval n) = some (z373.eval n) :=
  Packed.run_sound table [.right 1 255] h372 n

theorem h373 : Packed.run table [.steps 64] z373 = some ⟨z374,0,64⟩ := by decide +kernel
theorem r373 (n : Nat) : run0 table (0*n+64) (z373.eval n) = some (z374.eval n) :=
  Packed.run_sound table [.steps 64] h373 n

theorem h374 : Packed.run table [.steps 64] z374 = some ⟨z375,0,64⟩ := by decide +kernel
theorem r374 (n : Nat) : run0 table (0*n+64) (z374.eval n) = some (z375.eval n) :=
  Packed.run_sound table [.steps 64] h374 n

theorem h375 : Packed.run table [.steps 64] z375 = some ⟨z376,0,64⟩ := by decide +kernel
theorem r375 (n : Nat) : run0 table (0*n+64) (z375.eval n) = some (z376.eval n) :=
  Packed.run_sound table [.steps 64] h375 n

theorem h376 : Packed.run table [.steps 58] z376 = some ⟨z377,0,58⟩ := by decide +kernel
theorem r376 (n : Nat) : run0 table (0*n+58) (z376.eval n) = some (z377.eval n) :=
  Packed.run_sound table [.steps 58] h376 n

theorem h377 : Packed.run table [.steps 64] z377 = some ⟨z378,0,64⟩ := by decide +kernel
theorem r377 (n : Nat) : run0 table (0*n+64) (z377.eval n) = some (z378.eval n) :=
  Packed.run_sound table [.steps 64] h377 n

theorem h378 : Packed.run table [.steps 64] z378 = some ⟨z379,0,64⟩ := by decide +kernel
theorem r378 (n : Nat) : run0 table (0*n+64) (z378.eval n) = some (z379.eval n) :=
  Packed.run_sound table [.steps 64] h378 n

theorem h379 : Packed.run table [.steps 64] z379 = some ⟨z380,0,64⟩ := by decide +kernel
theorem r379 (n : Nat) : run0 table (0*n+64) (z379.eval n) = some (z380.eval n) :=
  Packed.run_sound table [.steps 64] h379 n

theorem h380 : Packed.run table [.left 0 405] z380 = some ⟨z381,405,0⟩ := by decide +kernel
theorem r380 (n : Nat) : run0 table (405*n+0) (z380.eval n) = some (z381.eval n) :=
  Packed.run_sound table [.left 0 405] h380 n

theorem h381 : Packed.run table [.steps 64] z381 = some ⟨z382,0,64⟩ := by decide +kernel
theorem r381 (n : Nat) : run0 table (0*n+64) (z381.eval n) = some (z382.eval n) :=
  Packed.run_sound table [.steps 64] h381 n

theorem h382 : Packed.run table [.steps 64] z382 = some ⟨z383,0,64⟩ := by decide +kernel
theorem r382 (n : Nat) : run0 table (0*n+64) (z382.eval n) = some (z383.eval n) :=
  Packed.run_sound table [.steps 64] h382 n

theorem h383 : Packed.run table [.steps 35] z383 = some ⟨z384,0,35⟩ := by decide +kernel
theorem r383 (n : Nat) : run0 table (0*n+35) (z383.eval n) = some (z384.eval n) :=
  Packed.run_sound table [.steps 35] h383 n

theorem part368 (n : Nat) : run0 table (1065*n+770) (z368.eval n) = some (z384.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r368 n) (r369 n)) (affineJoin (r370 n) (r371 n))) (affineJoin (affineJoin (r372 n) (r373 n)) (affineJoin (r374 n) (r375 n)))) (affineJoin (affineJoin (affineJoin (r376 n) (r377 n)) (affineJoin (r378 n) (r379 n))) (affineJoin (affineJoin (r380 n) (r381 n)) (affineJoin (r382 n) (r383 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

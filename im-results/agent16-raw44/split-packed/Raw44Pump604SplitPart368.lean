import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h368 : Packed.run table [.steps 64] z368 = some ⟨z369,0,64⟩ := by decide +kernel
theorem r368 (n : Nat) : run0 table (0*n+64) (z368.eval n) = some (z369.eval n) :=
  Packed.run_sound table [.steps 64] h368 n

theorem h369 : Packed.run table [.steps 17] z369 = some ⟨z370,0,17⟩ := by decide +kernel
theorem r369 (n : Nat) : run0 table (0*n+17) (z369.eval n) = some (z370.eval n) :=
  Packed.run_sound table [.steps 17] h369 n

theorem h370 : Packed.run table [.right 1 182] z370 = some ⟨z371,182,0⟩ := by decide +kernel
theorem r370 (n : Nat) : run0 table (182*n+0) (z370.eval n) = some (z371.eval n) :=
  Packed.run_sound table [.right 1 182] h370 n

theorem h371 : Packed.run table [.steps 23] z371 = some ⟨z372,0,23⟩ := by decide +kernel
theorem r371 (n : Nat) : run0 table (0*n+23) (z371.eval n) = some (z372.eval n) :=
  Packed.run_sound table [.steps 23] h371 n

theorem h372 : Packed.run table [.right 1 50] z372 = some ⟨z373,50,0⟩ := by decide +kernel
theorem r372 (n : Nat) : run0 table (50*n+0) (z372.eval n) = some (z373.eval n) :=
  Packed.run_sound table [.right 1 50] h372 n

theorem h373 : Packed.run table [.steps 64] z373 = some ⟨z374,0,64⟩ := by decide +kernel
theorem r373 (n : Nat) : run0 table (0*n+64) (z373.eval n) = some (z374.eval n) :=
  Packed.run_sound table [.steps 64] h373 n

theorem h374 : Packed.run table [.steps 24] z374 = some ⟨z375,0,24⟩ := by decide +kernel
theorem r374 (n : Nat) : run0 table (0*n+24) (z374.eval n) = some (z375.eval n) :=
  Packed.run_sound table [.steps 24] h374 n

theorem h375 : Packed.run table [.left 1 90] z375 = some ⟨z376,90,0⟩ := by decide +kernel
theorem r375 (n : Nat) : run0 table (90*n+0) (z375.eval n) = some (z376.eval n) :=
  Packed.run_sound table [.left 1 90] h375 n

theorem h376 : Packed.run table [.steps 33] z376 = some ⟨z377,0,33⟩ := by decide +kernel
theorem r376 (n : Nat) : run0 table (0*n+33) (z376.eval n) = some (z377.eval n) :=
  Packed.run_sound table [.steps 33] h376 n

theorem h377 : Packed.run table [.left 0 266] z377 = some ⟨z378,266,0⟩ := by decide +kernel
theorem r377 (n : Nat) : run0 table (266*n+0) (z377.eval n) = some (z378.eval n) :=
  Packed.run_sound table [.left 0 266] h377 n

theorem h378 : Packed.run table [.steps 64] z378 = some ⟨z379,0,64⟩ := by decide +kernel
theorem r378 (n : Nat) : run0 table (0*n+64) (z378.eval n) = some (z379.eval n) :=
  Packed.run_sound table [.steps 64] h378 n

theorem h379 : Packed.run table [.steps 64] z379 = some ⟨z380,0,64⟩ := by decide +kernel
theorem r379 (n : Nat) : run0 table (0*n+64) (z379.eval n) = some (z380.eval n) :=
  Packed.run_sound table [.steps 64] h379 n

theorem h380 : Packed.run table [.steps 64] z380 = some ⟨z381,0,64⟩ := by decide +kernel
theorem r380 (n : Nat) : run0 table (0*n+64) (z380.eval n) = some (z381.eval n) :=
  Packed.run_sound table [.steps 64] h380 n

theorem h381 : Packed.run table [.steps 58] z381 = some ⟨z382,0,58⟩ := by decide +kernel
theorem r381 (n : Nat) : run0 table (0*n+58) (z381.eval n) = some (z382.eval n) :=
  Packed.run_sound table [.steps 58] h381 n

theorem h382 : Packed.run table [.steps 64] z382 = some ⟨z383,0,64⟩ := by decide +kernel
theorem r382 (n : Nat) : run0 table (0*n+64) (z382.eval n) = some (z383.eval n) :=
  Packed.run_sound table [.steps 64] h382 n

theorem h383 : Packed.run table [.steps 23] z383 = some ⟨z384,0,23⟩ := by decide +kernel
theorem r383 (n : Nat) : run0 table (0*n+23) (z383.eval n) = some (z384.eval n) :=
  Packed.run_sound table [.steps 23] h383 n

theorem part368 (n : Nat) : run0 table (588*n+562) (z368.eval n) = some (z384.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r368 n) (r369 n)) (affineJoin (r370 n) (r371 n))) (affineJoin (affineJoin (r372 n) (r373 n)) (affineJoin (r374 n) (r375 n)))) (affineJoin (affineJoin (affineJoin (r376 n) (r377 n)) (affineJoin (r378 n) (r379 n))) (affineJoin (affineJoin (r380 n) (r381 n)) (affineJoin (r382 n) (r383 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

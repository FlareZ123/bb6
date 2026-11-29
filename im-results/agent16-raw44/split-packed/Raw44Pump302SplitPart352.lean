import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h352 : Packed.run table [.steps 64] z352 = some ⟨z353,0,64⟩ := by decide +kernel
theorem r352 (n : Nat) : run0 table (0*n+64) (z352.eval n) = some (z353.eval n) :=
  Packed.run_sound table [.steps 64] h352 n

theorem h353 : Packed.run table [.steps 64] z353 = some ⟨z354,0,64⟩ := by decide +kernel
theorem r353 (n : Nat) : run0 table (0*n+64) (z353.eval n) = some (z354.eval n) :=
  Packed.run_sound table [.steps 64] h353 n

theorem h354 : Packed.run table [.steps 58] z354 = some ⟨z355,0,58⟩ := by decide +kernel
theorem r354 (n : Nat) : run0 table (0*n+58) (z354.eval n) = some (z355.eval n) :=
  Packed.run_sound table [.steps 58] h354 n

theorem h355 : Packed.run table [.steps 64] z355 = some ⟨z356,0,64⟩ := by decide +kernel
theorem r355 (n : Nat) : run0 table (0*n+64) (z355.eval n) = some (z356.eval n) :=
  Packed.run_sound table [.steps 64] h355 n

theorem h356 : Packed.run table [.steps 50] z356 = some ⟨z357,0,50⟩ := by decide +kernel
theorem r356 (n : Nat) : run0 table (0*n+50) (z356.eval n) = some (z357.eval n) :=
  Packed.run_sound table [.steps 50] h356 n

theorem h357 : Packed.run table [.left 0 405] z357 = some ⟨z358,405,0⟩ := by decide +kernel
theorem r357 (n : Nat) : run0 table (405*n+0) (z357.eval n) = some (z358.eval n) :=
  Packed.run_sound table [.left 0 405] h357 n

theorem h358 : Packed.run table [.steps 64] z358 = some ⟨z359,0,64⟩ := by decide +kernel
theorem r358 (n : Nat) : run0 table (0*n+64) (z358.eval n) = some (z359.eval n) :=
  Packed.run_sound table [.steps 64] h358 n

theorem h359 : Packed.run table [.steps 64] z359 = some ⟨z360,0,64⟩ := by decide +kernel
theorem r359 (n : Nat) : run0 table (0*n+64) (z359.eval n) = some (z360.eval n) :=
  Packed.run_sound table [.steps 64] h359 n

theorem h360 : Packed.run table [.steps 35] z360 = some ⟨z361,0,35⟩ := by decide +kernel
theorem r360 (n : Nat) : run0 table (0*n+35) (z360.eval n) = some (z361.eval n) :=
  Packed.run_sound table [.steps 35] h360 n

theorem h361 : Packed.run table [.right 2 255] z361 = some ⟨z362,255,0⟩ := by decide +kernel
theorem r361 (n : Nat) : run0 table (255*n+0) (z361.eval n) = some (z362.eval n) :=
  Packed.run_sound table [.right 2 255] h361 n

theorem h362 : Packed.run table [.steps 64] z362 = some ⟨z363,0,64⟩ := by decide +kernel
theorem r362 (n : Nat) : run0 table (0*n+64) (z362.eval n) = some (z363.eval n) :=
  Packed.run_sound table [.steps 64] h362 n

theorem h363 : Packed.run table [.steps 64] z363 = some ⟨z364,0,64⟩ := by decide +kernel
theorem r363 (n : Nat) : run0 table (0*n+64) (z363.eval n) = some (z364.eval n) :=
  Packed.run_sound table [.steps 64] h363 n

theorem h364 : Packed.run table [.steps 64] z364 = some ⟨z365,0,64⟩ := by decide +kernel
theorem r364 (n : Nat) : run0 table (0*n+64) (z364.eval n) = some (z365.eval n) :=
  Packed.run_sound table [.steps 64] h364 n

theorem h365 : Packed.run table [.steps 58] z365 = some ⟨z366,0,58⟩ := by decide +kernel
theorem r365 (n : Nat) : run0 table (0*n+58) (z365.eval n) = some (z366.eval n) :=
  Packed.run_sound table [.steps 58] h365 n

theorem h366 : Packed.run table [.steps 64] z366 = some ⟨z367,0,64⟩ := by decide +kernel
theorem r366 (n : Nat) : run0 table (0*n+64) (z366.eval n) = some (z367.eval n) :=
  Packed.run_sound table [.steps 64] h366 n

theorem h367 : Packed.run table [.steps 57] z367 = some ⟨z368,0,57⟩ := by decide +kernel
theorem r367 (n : Nat) : run0 table (0*n+57) (z367.eval n) = some (z368.eval n) :=
  Packed.run_sound table [.steps 57] h367 n

theorem part352 (n : Nat) : run0 table (660*n+834) (z352.eval n) = some (z368.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r352 n) (r353 n)) (affineJoin (r354 n) (r355 n))) (affineJoin (affineJoin (r356 n) (r357 n)) (affineJoin (r358 n) (r359 n)))) (affineJoin (affineJoin (affineJoin (r360 n) (r361 n)) (affineJoin (r362 n) (r363 n))) (affineJoin (affineJoin (r364 n) (r365 n)) (affineJoin (r366 n) (r367 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

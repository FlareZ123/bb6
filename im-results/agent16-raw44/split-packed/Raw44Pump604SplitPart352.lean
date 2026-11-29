import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h352 : Packed.run table [.steps 58] z352 = some ⟨z353,0,58⟩ := by decide +kernel
theorem r352 (n : Nat) : run0 table (0*n+58) (z352.eval n) = some (z353.eval n) :=
  Packed.run_sound table [.steps 58] h352 n

theorem h353 : Packed.run table [.steps 55] z353 = some ⟨z354,0,55⟩ := by decide +kernel
theorem r353 (n : Nat) : run0 table (0*n+55) (z353.eval n) = some (z354.eval n) :=
  Packed.run_sound table [.steps 55] h353 n

theorem h354 : Packed.run table [.right 1 182] z354 = some ⟨z355,182,0⟩ := by decide +kernel
theorem r354 (n : Nat) : run0 table (182*n+0) (z354.eval n) = some (z355.eval n) :=
  Packed.run_sound table [.right 1 182] h354 n

theorem h355 : Packed.run table [.steps 23] z355 = some ⟨z356,0,23⟩ := by decide +kernel
theorem r355 (n : Nat) : run0 table (0*n+23) (z355.eval n) = some (z356.eval n) :=
  Packed.run_sound table [.steps 23] h355 n

theorem h356 : Packed.run table [.right 1 50] z356 = some ⟨z357,50,0⟩ := by decide +kernel
theorem r356 (n : Nat) : run0 table (50*n+0) (z356.eval n) = some (z357.eval n) :=
  Packed.run_sound table [.right 1 50] h356 n

theorem h357 : Packed.run table [.steps 64] z357 = some ⟨z358,0,64⟩ := by decide +kernel
theorem r357 (n : Nat) : run0 table (0*n+64) (z357.eval n) = some (z358.eval n) :=
  Packed.run_sound table [.steps 64] h357 n

theorem h358 : Packed.run table [.steps 64] z358 = some ⟨z359,0,64⟩ := by decide +kernel
theorem r358 (n : Nat) : run0 table (0*n+64) (z358.eval n) = some (z359.eval n) :=
  Packed.run_sound table [.steps 64] h358 n

theorem h359 : Packed.run table [.steps 6] z359 = some ⟨z360,0,6⟩ := by decide +kernel
theorem r359 (n : Nat) : run0 table (0*n+6) (z359.eval n) = some (z360.eval n) :=
  Packed.run_sound table [.steps 6] h359 n

theorem h360 : Packed.run table [.left 1 90] z360 = some ⟨z361,90,0⟩ := by decide +kernel
theorem r360 (n : Nat) : run0 table (90*n+0) (z360.eval n) = some (z361.eval n) :=
  Packed.run_sound table [.left 1 90] h360 n

theorem h361 : Packed.run table [.steps 33] z361 = some ⟨z362,0,33⟩ := by decide +kernel
theorem r361 (n : Nat) : run0 table (0*n+33) (z361.eval n) = some (z362.eval n) :=
  Packed.run_sound table [.steps 33] h361 n

theorem h362 : Packed.run table [.left 0 266] z362 = some ⟨z363,266,0⟩ := by decide +kernel
theorem r362 (n : Nat) : run0 table (266*n+0) (z362.eval n) = some (z363.eval n) :=
  Packed.run_sound table [.left 0 266] h362 n

theorem h363 : Packed.run table [.steps 64] z363 = some ⟨z364,0,64⟩ := by decide +kernel
theorem r363 (n : Nat) : run0 table (0*n+64) (z363.eval n) = some (z364.eval n) :=
  Packed.run_sound table [.steps 64] h363 n

theorem h364 : Packed.run table [.steps 64] z364 = some ⟨z365,0,64⟩ := by decide +kernel
theorem r364 (n : Nat) : run0 table (0*n+64) (z364.eval n) = some (z365.eval n) :=
  Packed.run_sound table [.steps 64] h364 n

theorem h365 : Packed.run table [.steps 64] z365 = some ⟨z366,0,64⟩ := by decide +kernel
theorem r365 (n : Nat) : run0 table (0*n+64) (z365.eval n) = some (z366.eval n) :=
  Packed.run_sound table [.steps 64] h365 n

theorem h366 : Packed.run table [.steps 58] z366 = some ⟨z367,0,58⟩ := by decide +kernel
theorem r366 (n : Nat) : run0 table (0*n+58) (z366.eval n) = some (z367.eval n) :=
  Packed.run_sound table [.steps 58] h366 n

theorem h367 : Packed.run table [.steps 64] z367 = some ⟨z368,0,64⟩ := by decide +kernel
theorem r367 (n : Nat) : run0 table (0*n+64) (z367.eval n) = some (z368.eval n) :=
  Packed.run_sound table [.steps 64] h367 n

theorem part352 (n : Nat) : run0 table (588*n+617) (z352.eval n) = some (z368.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r352 n) (r353 n)) (affineJoin (r354 n) (r355 n))) (affineJoin (affineJoin (r356 n) (r357 n)) (affineJoin (r358 n) (r359 n)))) (affineJoin (affineJoin (affineJoin (r360 n) (r361 n)) (affineJoin (r362 n) (r363 n))) (affineJoin (affineJoin (r364 n) (r365 n)) (affineJoin (r366 n) (r367 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

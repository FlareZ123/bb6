import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h384 : Packed.run table [.right 2 255] z384 = some ⟨z385,255,0⟩ := by decide +kernel
theorem r384 (n : Nat) : run0 table (255*n+0) (z384.eval n) = some (z385.eval n) :=
  Packed.run_sound table [.right 2 255] h384 n

theorem h385 : Packed.run table [.steps 64] z385 = some ⟨z386,0,64⟩ := by decide +kernel
theorem r385 (n : Nat) : run0 table (0*n+64) (z385.eval n) = some (z386.eval n) :=
  Packed.run_sound table [.steps 64] h385 n

theorem h386 : Packed.run table [.steps 64] z386 = some ⟨z387,0,64⟩ := by decide +kernel
theorem r386 (n : Nat) : run0 table (0*n+64) (z386.eval n) = some (z387.eval n) :=
  Packed.run_sound table [.steps 64] h386 n

theorem h387 : Packed.run table [.steps 64] z387 = some ⟨z388,0,64⟩ := by decide +kernel
theorem r387 (n : Nat) : run0 table (0*n+64) (z387.eval n) = some (z388.eval n) :=
  Packed.run_sound table [.steps 64] h387 n

theorem h388 : Packed.run table [.steps 58] z388 = some ⟨z389,0,58⟩ := by decide +kernel
theorem r388 (n : Nat) : run0 table (0*n+58) (z388.eval n) = some (z389.eval n) :=
  Packed.run_sound table [.steps 58] h388 n

theorem h389 : Packed.run table [.steps 64] z389 = some ⟨z390,0,64⟩ := by decide +kernel
theorem r389 (n : Nat) : run0 table (0*n+64) (z389.eval n) = some (z390.eval n) :=
  Packed.run_sound table [.steps 64] h389 n

theorem h390 : Packed.run table [.steps 64] z390 = some ⟨z391,0,64⟩ := by decide +kernel
theorem r390 (n : Nat) : run0 table (0*n+64) (z390.eval n) = some (z391.eval n) :=
  Packed.run_sound table [.steps 64] h390 n

theorem h391 : Packed.run table [.steps 7] z391 = some ⟨z392,0,7⟩ := by decide +kernel
theorem r391 (n : Nat) : run0 table (0*n+7) (z391.eval n) = some (z392.eval n) :=
  Packed.run_sound table [.steps 7] h391 n

theorem h392 : Packed.run table [.left 0 405] z392 = some ⟨z393,405,0⟩ := by decide +kernel
theorem r392 (n : Nat) : run0 table (405*n+0) (z392.eval n) = some (z393.eval n) :=
  Packed.run_sound table [.left 0 405] h392 n

theorem h393 : Packed.run table [.steps 64] z393 = some ⟨z394,0,64⟩ := by decide +kernel
theorem r393 (n : Nat) : run0 table (0*n+64) (z393.eval n) = some (z394.eval n) :=
  Packed.run_sound table [.steps 64] h393 n

theorem h394 : Packed.run table [.steps 64] z394 = some ⟨z395,0,64⟩ := by decide +kernel
theorem r394 (n : Nat) : run0 table (0*n+64) (z394.eval n) = some (z395.eval n) :=
  Packed.run_sound table [.steps 64] h394 n

theorem h395 : Packed.run table [.steps 37] z395 = some ⟨z396,0,37⟩ := by decide +kernel
theorem r395 (n : Nat) : run0 table (0*n+37) (z395.eval n) = some (z396.eval n) :=
  Packed.run_sound table [.steps 37] h395 n

theorem h396 : Packed.run table [.right 1 255] z396 = some ⟨z397,255,0⟩ := by decide +kernel
theorem r396 (n : Nat) : run0 table (255*n+0) (z396.eval n) = some (z397.eval n) :=
  Packed.run_sound table [.right 1 255] h396 n

theorem h397 : Packed.run table [.steps 64] z397 = some ⟨z398,0,64⟩ := by decide +kernel
theorem r397 (n : Nat) : run0 table (0*n+64) (z397.eval n) = some (z398.eval n) :=
  Packed.run_sound table [.steps 64] h397 n

theorem h398 : Packed.run table [.steps 64] z398 = some ⟨z399,0,64⟩ := by decide +kernel
theorem r398 (n : Nat) : run0 table (0*n+64) (z398.eval n) = some (z399.eval n) :=
  Packed.run_sound table [.steps 64] h398 n

theorem h399 : Packed.run table [.steps 64] z399 = some ⟨z400,0,64⟩ := by decide +kernel
theorem r399 (n : Nat) : run0 table (0*n+64) (z399.eval n) = some (z400.eval n) :=
  Packed.run_sound table [.steps 64] h399 n

theorem part384 (n : Nat) : run0 table (915*n+742) (z384.eval n) = some (z400.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r384 n) (r385 n)) (affineJoin (r386 n) (r387 n))) (affineJoin (affineJoin (r388 n) (r389 n)) (affineJoin (r390 n) (r391 n)))) (affineJoin (affineJoin (affineJoin (r392 n) (r393 n)) (affineJoin (r394 n) (r395 n))) (affineJoin (affineJoin (r396 n) (r397 n)) (affineJoin (r398 n) (r399 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

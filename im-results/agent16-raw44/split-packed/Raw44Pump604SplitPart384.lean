import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h384 : Packed.run table [.right 1 182] z384 = some ⟨z385,182,0⟩ := by decide +kernel
theorem r384 (n : Nat) : run0 table (182*n+0) (z384.eval n) = some (z385.eval n) :=
  Packed.run_sound table [.right 1 182] h384 n

theorem h385 : Packed.run table [.steps 23] z385 = some ⟨z386,0,23⟩ := by decide +kernel
theorem r385 (n : Nat) : run0 table (0*n+23) (z385.eval n) = some (z386.eval n) :=
  Packed.run_sound table [.steps 23] h385 n

theorem h386 : Packed.run table [.right 1 50] z386 = some ⟨z387,50,0⟩ := by decide +kernel
theorem r386 (n : Nat) : run0 table (50*n+0) (z386.eval n) = some (z387.eval n) :=
  Packed.run_sound table [.right 1 50] h386 n

theorem h387 : Packed.run table [.steps 64] z387 = some ⟨z388,0,64⟩ := by decide +kernel
theorem r387 (n : Nat) : run0 table (0*n+64) (z387.eval n) = some (z388.eval n) :=
  Packed.run_sound table [.steps 64] h387 n

theorem h388 : Packed.run table [.steps 24] z388 = some ⟨z389,0,24⟩ := by decide +kernel
theorem r388 (n : Nat) : run0 table (0*n+24) (z388.eval n) = some (z389.eval n) :=
  Packed.run_sound table [.steps 24] h388 n

theorem h389 : Packed.run table [.left 1 90] z389 = some ⟨z390,90,0⟩ := by decide +kernel
theorem r389 (n : Nat) : run0 table (90*n+0) (z389.eval n) = some (z390.eval n) :=
  Packed.run_sound table [.left 1 90] h389 n

theorem h390 : Packed.run table [.steps 33] z390 = some ⟨z391,0,33⟩ := by decide +kernel
theorem r390 (n : Nat) : run0 table (0*n+33) (z390.eval n) = some (z391.eval n) :=
  Packed.run_sound table [.steps 33] h390 n

theorem h391 : Packed.run table [.left 0 266] z391 = some ⟨z392,266,0⟩ := by decide +kernel
theorem r391 (n : Nat) : run0 table (266*n+0) (z391.eval n) = some (z392.eval n) :=
  Packed.run_sound table [.left 0 266] h391 n

theorem h392 : Packed.run table [.steps 64] z392 = some ⟨z393,0,64⟩ := by decide +kernel
theorem r392 (n : Nat) : run0 table (0*n+64) (z392.eval n) = some (z393.eval n) :=
  Packed.run_sound table [.steps 64] h392 n

theorem h393 : Packed.run table [.steps 64] z393 = some ⟨z394,0,64⟩ := by decide +kernel
theorem r393 (n : Nat) : run0 table (0*n+64) (z393.eval n) = some (z394.eval n) :=
  Packed.run_sound table [.steps 64] h393 n

theorem h394 : Packed.run table [.steps 64] z394 = some ⟨z395,0,64⟩ := by decide +kernel
theorem r394 (n : Nat) : run0 table (0*n+64) (z394.eval n) = some (z395.eval n) :=
  Packed.run_sound table [.steps 64] h394 n

theorem h395 : Packed.run table [.steps 58] z395 = some ⟨z396,0,58⟩ := by decide +kernel
theorem r395 (n : Nat) : run0 table (0*n+58) (z395.eval n) = some (z396.eval n) :=
  Packed.run_sound table [.steps 58] h395 n

theorem h396 : Packed.run table [.steps 64] z396 = some ⟨z397,0,64⟩ := by decide +kernel
theorem r396 (n : Nat) : run0 table (0*n+64) (z396.eval n) = some (z397.eval n) :=
  Packed.run_sound table [.steps 64] h396 n

theorem h397 : Packed.run table [.steps 37] z397 = some ⟨z398,0,37⟩ := by decide +kernel
theorem r397 (n : Nat) : run0 table (0*n+37) (z397.eval n) = some (z398.eval n) :=
  Packed.run_sound table [.steps 37] h397 n

theorem h398 : Packed.run table [.right 1 182] z398 = some ⟨z399,182,0⟩ := by decide +kernel
theorem r398 (n : Nat) : run0 table (182*n+0) (z398.eval n) = some (z399.eval n) :=
  Packed.run_sound table [.right 1 182] h398 n

theorem h399 : Packed.run table [.steps 23] z399 = some ⟨z400,0,23⟩ := by decide +kernel
theorem r399 (n : Nat) : run0 table (0*n+23) (z399.eval n) = some (z400.eval n) :=
  Packed.run_sound table [.steps 23] h399 n

theorem part384 (n : Nat) : run0 table (770*n+518) (z384.eval n) = some (z400.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r384 n) (r385 n)) (affineJoin (r386 n) (r387 n))) (affineJoin (affineJoin (r388 n) (r389 n)) (affineJoin (r390 n) (r391 n)))) (affineJoin (affineJoin (affineJoin (r392 n) (r393 n)) (affineJoin (r394 n) (r395 n))) (affineJoin (affineJoin (r396 n) (r397 n)) (affineJoin (r398 n) (r399 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

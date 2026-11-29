import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h400 : Packed.run table [.right 1 50] z400 = some ⟨z401,50,0⟩ := by decide +kernel
theorem r400 (n : Nat) : run0 table (50*n+0) (z400.eval n) = some (z401.eval n) :=
  Packed.run_sound table [.right 1 50] h400 n

theorem h401 : Packed.run table [.steps 64] z401 = some ⟨z402,0,64⟩ := by decide +kernel
theorem r401 (n : Nat) : run0 table (0*n+64) (z401.eval n) = some (z402.eval n) :=
  Packed.run_sound table [.steps 64] h401 n

theorem h402 : Packed.run table [.steps 24] z402 = some ⟨z403,0,24⟩ := by decide +kernel
theorem r402 (n : Nat) : run0 table (0*n+24) (z402.eval n) = some (z403.eval n) :=
  Packed.run_sound table [.steps 24] h402 n

theorem h403 : Packed.run table [.left 1 90] z403 = some ⟨z404,90,0⟩ := by decide +kernel
theorem r403 (n : Nat) : run0 table (90*n+0) (z403.eval n) = some (z404.eval n) :=
  Packed.run_sound table [.left 1 90] h403 n

theorem h404 : Packed.run table [.steps 33] z404 = some ⟨z405,0,33⟩ := by decide +kernel
theorem r404 (n : Nat) : run0 table (0*n+33) (z404.eval n) = some (z405.eval n) :=
  Packed.run_sound table [.steps 33] h404 n

theorem h405 : Packed.run table [.left 0 266] z405 = some ⟨z406,266,0⟩ := by decide +kernel
theorem r405 (n : Nat) : run0 table (266*n+0) (z405.eval n) = some (z406.eval n) :=
  Packed.run_sound table [.left 0 266] h405 n

theorem h406 : Packed.run table [.steps 64] z406 = some ⟨z407,0,64⟩ := by decide +kernel
theorem r406 (n : Nat) : run0 table (0*n+64) (z406.eval n) = some (z407.eval n) :=
  Packed.run_sound table [.steps 64] h406 n

theorem h407 : Packed.run table [.steps 64] z407 = some ⟨z408,0,64⟩ := by decide +kernel
theorem r407 (n : Nat) : run0 table (0*n+64) (z407.eval n) = some (z408.eval n) :=
  Packed.run_sound table [.steps 64] h407 n

theorem h408 : Packed.run table [.steps 64] z408 = some ⟨z409,0,64⟩ := by decide +kernel
theorem r408 (n : Nat) : run0 table (0*n+64) (z408.eval n) = some (z409.eval n) :=
  Packed.run_sound table [.steps 64] h408 n

theorem h409 : Packed.run table [.steps 58] z409 = some ⟨z410,0,58⟩ := by decide +kernel
theorem r409 (n : Nat) : run0 table (0*n+58) (z409.eval n) = some (z410.eval n) :=
  Packed.run_sound table [.steps 58] h409 n

theorem h410 : Packed.run table [.steps 64] z410 = some ⟨z411,0,64⟩ := by decide +kernel
theorem r410 (n : Nat) : run0 table (0*n+64) (z410.eval n) = some (z411.eval n) :=
  Packed.run_sound table [.steps 64] h410 n

theorem h411 : Packed.run table [.steps 64] z411 = some ⟨z412,0,64⟩ := by decide +kernel
theorem r411 (n : Nat) : run0 table (0*n+64) (z411.eval n) = some (z412.eval n) :=
  Packed.run_sound table [.steps 64] h411 n

theorem h412 : Packed.run table [.steps 64] z412 = some ⟨z413,0,64⟩ := by decide +kernel
theorem r412 (n : Nat) : run0 table (0*n+64) (z412.eval n) = some (z413.eval n) :=
  Packed.run_sound table [.steps 64] h412 n

theorem h413 : Packed.run table [.steps 58] z413 = some ⟨z414,0,58⟩ := by decide +kernel
theorem r413 (n : Nat) : run0 table (0*n+58) (z413.eval n) = some (z414.eval n) :=
  Packed.run_sound table [.steps 58] h413 n

theorem h414 : Packed.run table [.steps 64] z414 = some ⟨z415,0,64⟩ := by decide +kernel
theorem r414 (n : Nat) : run0 table (0*n+64) (z414.eval n) = some (z415.eval n) :=
  Packed.run_sound table [.steps 64] h414 n

theorem h415 : Packed.run table [.steps 64] z415 = some ⟨z416,0,64⟩ := by decide +kernel
theorem r415 (n : Nat) : run0 table (0*n+64) (z415.eval n) = some (z416.eval n) :=
  Packed.run_sound table [.steps 64] h415 n

theorem part400 (n : Nat) : run0 table (406*n+749) (z400.eval n) = some (z416.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r400 n) (r401 n)) (affineJoin (r402 n) (r403 n))) (affineJoin (affineJoin (r404 n) (r405 n)) (affineJoin (r406 n) (r407 n)))) (affineJoin (affineJoin (affineJoin (r408 n) (r409 n)) (affineJoin (r410 n) (r411 n))) (affineJoin (affineJoin (r412 n) (r413 n)) (affineJoin (r414 n) (r415 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

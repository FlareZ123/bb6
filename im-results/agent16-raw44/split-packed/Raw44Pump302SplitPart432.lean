import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h432 : Packed.run table [.steps 64] z432 = some ⟨z433,0,64⟩ := by decide +kernel
theorem r432 (n : Nat) : run0 table (0*n+64) (z432.eval n) = some (z433.eval n) :=
  Packed.run_sound table [.steps 64] h432 n

theorem h433 : Packed.run table [.steps 35] z433 = some ⟨z434,0,35⟩ := by decide +kernel
theorem r433 (n : Nat) : run0 table (0*n+35) (z433.eval n) = some (z434.eval n) :=
  Packed.run_sound table [.steps 35] h433 n

theorem h434 : Packed.run table [.right 2 255] z434 = some ⟨z435,255,0⟩ := by decide +kernel
theorem r434 (n : Nat) : run0 table (255*n+0) (z434.eval n) = some (z435.eval n) :=
  Packed.run_sound table [.right 2 255] h434 n

theorem h435 : Packed.run table [.steps 64] z435 = some ⟨z436,0,64⟩ := by decide +kernel
theorem r435 (n : Nat) : run0 table (0*n+64) (z435.eval n) = some (z436.eval n) :=
  Packed.run_sound table [.steps 64] h435 n

theorem h436 : Packed.run table [.steps 64] z436 = some ⟨z437,0,64⟩ := by decide +kernel
theorem r436 (n : Nat) : run0 table (0*n+64) (z436.eval n) = some (z437.eval n) :=
  Packed.run_sound table [.steps 64] h436 n

theorem h437 : Packed.run table [.steps 64] z437 = some ⟨z438,0,64⟩ := by decide +kernel
theorem r437 (n : Nat) : run0 table (0*n+64) (z437.eval n) = some (z438.eval n) :=
  Packed.run_sound table [.steps 64] h437 n

theorem h438 : Packed.run table [.steps 58] z438 = some ⟨z439,0,58⟩ := by decide +kernel
theorem r438 (n : Nat) : run0 table (0*n+58) (z438.eval n) = some (z439.eval n) :=
  Packed.run_sound table [.steps 58] h438 n

theorem h439 : Packed.run table [.steps 64] z439 = some ⟨z440,0,64⟩ := by decide +kernel
theorem r439 (n : Nat) : run0 table (0*n+64) (z439.eval n) = some (z440.eval n) :=
  Packed.run_sound table [.steps 64] h439 n

theorem h440 : Packed.run table [.steps 64] z440 = some ⟨z441,0,64⟩ := by decide +kernel
theorem r440 (n : Nat) : run0 table (0*n+64) (z440.eval n) = some (z441.eval n) :=
  Packed.run_sound table [.steps 64] h440 n

theorem h441 : Packed.run table [.steps 37] z441 = some ⟨z442,0,37⟩ := by decide +kernel
theorem r441 (n : Nat) : run0 table (0*n+37) (z441.eval n) = some (z442.eval n) :=
  Packed.run_sound table [.steps 37] h441 n

theorem h442 : Packed.run table [.left 0 405] z442 = some ⟨z443,405,0⟩ := by decide +kernel
theorem r442 (n : Nat) : run0 table (405*n+0) (z442.eval n) = some (z443.eval n) :=
  Packed.run_sound table [.left 0 405] h442 n

theorem h443 : Packed.run table [.steps 64] z443 = some ⟨z444,0,64⟩ := by decide +kernel
theorem r443 (n : Nat) : run0 table (0*n+64) (z443.eval n) = some (z444.eval n) :=
  Packed.run_sound table [.steps 64] h443 n

theorem h444 : Packed.run table [.steps 64] z444 = some ⟨z445,0,64⟩ := by decide +kernel
theorem r444 (n : Nat) : run0 table (0*n+64) (z444.eval n) = some (z445.eval n) :=
  Packed.run_sound table [.steps 64] h444 n

theorem h445 : Packed.run table [.steps 37] z445 = some ⟨z446,0,37⟩ := by decide +kernel
theorem r445 (n : Nat) : run0 table (0*n+37) (z445.eval n) = some (z446.eval n) :=
  Packed.run_sound table [.steps 37] h445 n

theorem h446 : Packed.run table [.right 1 255] z446 = some ⟨z447,255,0⟩ := by decide +kernel
theorem r446 (n : Nat) : run0 table (255*n+0) (z446.eval n) = some (z447.eval n) :=
  Packed.run_sound table [.right 1 255] h446 n

theorem h447 : Packed.run table [.steps 64] z447 = some ⟨z448,0,64⟩ := by decide +kernel
theorem r447 (n : Nat) : run0 table (0*n+64) (z447.eval n) = some (z448.eval n) :=
  Packed.run_sound table [.steps 64] h447 n

theorem part432 (n : Nat) : run0 table (915*n+743) (z432.eval n) = some (z448.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r432 n) (r433 n)) (affineJoin (r434 n) (r435 n))) (affineJoin (affineJoin (r436 n) (r437 n)) (affineJoin (r438 n) (r439 n)))) (affineJoin (affineJoin (affineJoin (r440 n) (r441 n)) (affineJoin (r442 n) (r443 n))) (affineJoin (affineJoin (r444 n) (r445 n)) (affineJoin (r446 n) (r447 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

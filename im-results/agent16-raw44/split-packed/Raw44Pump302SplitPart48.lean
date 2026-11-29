import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h48 : Packed.run table [.right 1 255] z48 = some ⟨z49,255,0⟩ := by decide +kernel
theorem r48 (n : Nat) : run0 table (255*n+0) (z48.eval n) = some (z49.eval n) :=
  Packed.run_sound table [.right 1 255] h48 n

theorem h49 : Packed.run table [.steps 64] z49 = some ⟨z50,0,64⟩ := by decide +kernel
theorem r49 (n : Nat) : run0 table (0*n+64) (z49.eval n) = some (z50.eval n) :=
  Packed.run_sound table [.steps 64] h49 n

theorem h50 : Packed.run table [.steps 22] z50 = some ⟨z51,0,22⟩ := by decide +kernel
theorem r50 (n : Nat) : run0 table (0*n+22) (z50.eval n) = some (z51.eval n) :=
  Packed.run_sound table [.steps 22] h50 n

theorem h51 : Packed.run table [.left 0 405] z51 = some ⟨z52,405,0⟩ := by decide +kernel
theorem r51 (n : Nat) : run0 table (405*n+0) (z51.eval n) = some (z52.eval n) :=
  Packed.run_sound table [.left 0 405] h51 n

theorem h52 : Packed.run table [.steps 64] z52 = some ⟨z53,0,64⟩ := by decide +kernel
theorem r52 (n : Nat) : run0 table (0*n+64) (z52.eval n) = some (z53.eval n) :=
  Packed.run_sound table [.steps 64] h52 n

theorem h53 : Packed.run table [.steps 64] z53 = some ⟨z54,0,64⟩ := by decide +kernel
theorem r53 (n : Nat) : run0 table (0*n+64) (z53.eval n) = some (z54.eval n) :=
  Packed.run_sound table [.steps 64] h53 n

theorem h54 : Packed.run table [.steps 35] z54 = some ⟨z55,0,35⟩ := by decide +kernel
theorem r54 (n : Nat) : run0 table (0*n+35) (z54.eval n) = some (z55.eval n) :=
  Packed.run_sound table [.steps 35] h54 n

theorem h55 : Packed.run table [.right 2 255] z55 = some ⟨z56,255,0⟩ := by decide +kernel
theorem r55 (n : Nat) : run0 table (255*n+0) (z55.eval n) = some (z56.eval n) :=
  Packed.run_sound table [.right 2 255] h55 n

theorem h56 : Packed.run table [.steps 64] z56 = some ⟨z57,0,64⟩ := by decide +kernel
theorem r56 (n : Nat) : run0 table (0*n+64) (z56.eval n) = some (z57.eval n) :=
  Packed.run_sound table [.steps 64] h56 n

theorem h57 : Packed.run table [.steps 64] z57 = some ⟨z58,0,64⟩ := by decide +kernel
theorem r57 (n : Nat) : run0 table (0*n+64) (z57.eval n) = some (z58.eval n) :=
  Packed.run_sound table [.steps 64] h57 n

theorem h58 : Packed.run table [.steps 5] z58 = some ⟨z59,0,5⟩ := by decide +kernel
theorem r58 (n : Nat) : run0 table (0*n+5) (z58.eval n) = some (z59.eval n) :=
  Packed.run_sound table [.steps 5] h58 n

theorem h59 : Packed.run table [.left 0 405] z59 = some ⟨z60,405,0⟩ := by decide +kernel
theorem r59 (n : Nat) : run0 table (405*n+0) (z59.eval n) = some (z60.eval n) :=
  Packed.run_sound table [.left 0 405] h59 n

theorem h60 : Packed.run table [.steps 64] z60 = some ⟨z61,0,64⟩ := by decide +kernel
theorem r60 (n : Nat) : run0 table (0*n+64) (z60.eval n) = some (z61.eval n) :=
  Packed.run_sound table [.steps 64] h60 n

theorem h61 : Packed.run table [.steps 64] z61 = some ⟨z62,0,64⟩ := by decide +kernel
theorem r61 (n : Nat) : run0 table (0*n+64) (z61.eval n) = some (z62.eval n) :=
  Packed.run_sound table [.steps 64] h61 n

theorem h62 : Packed.run table [.steps 37] z62 = some ⟨z63,0,37⟩ := by decide +kernel
theorem r62 (n : Nat) : run0 table (0*n+37) (z62.eval n) = some (z63.eval n) :=
  Packed.run_sound table [.steps 37] h62 n

theorem h63 : Packed.run table [.right 1 255] z63 = some ⟨z64,255,0⟩ := by decide +kernel
theorem r63 (n : Nat) : run0 table (255*n+0) (z63.eval n) = some (z64.eval n) :=
  Packed.run_sound table [.right 1 255] h63 n

theorem part48 (n : Nat) : run0 table (1575*n+547) (z48.eval n) = some (z64.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r48 n) (r49 n)) (affineJoin (r50 n) (r51 n))) (affineJoin (affineJoin (r52 n) (r53 n)) (affineJoin (r54 n) (r55 n)))) (affineJoin (affineJoin (affineJoin (r56 n) (r57 n)) (affineJoin (r58 n) (r59 n))) (affineJoin (affineJoin (r60 n) (r61 n)) (affineJoin (r62 n) (r63 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

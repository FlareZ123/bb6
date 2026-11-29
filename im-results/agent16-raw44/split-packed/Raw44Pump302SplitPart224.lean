import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h224 : Packed.run table [.left 0 405] z224 = some ⟨z225,405,0⟩ := by decide +kernel
theorem r224 (n : Nat) : run0 table (405*n+0) (z224.eval n) = some (z225.eval n) :=
  Packed.run_sound table [.left 0 405] h224 n

theorem h225 : Packed.run table [.steps 64] z225 = some ⟨z226,0,64⟩ := by decide +kernel
theorem r225 (n : Nat) : run0 table (0*n+64) (z225.eval n) = some (z226.eval n) :=
  Packed.run_sound table [.steps 64] h225 n

theorem h226 : Packed.run table [.steps 64] z226 = some ⟨z227,0,64⟩ := by decide +kernel
theorem r226 (n : Nat) : run0 table (0*n+64) (z226.eval n) = some (z227.eval n) :=
  Packed.run_sound table [.steps 64] h226 n

theorem h227 : Packed.run table [.steps 35] z227 = some ⟨z228,0,35⟩ := by decide +kernel
theorem r227 (n : Nat) : run0 table (0*n+35) (z227.eval n) = some (z228.eval n) :=
  Packed.run_sound table [.steps 35] h227 n

theorem h228 : Packed.run table [.right 2 255] z228 = some ⟨z229,255,0⟩ := by decide +kernel
theorem r228 (n : Nat) : run0 table (255*n+0) (z228.eval n) = some (z229.eval n) :=
  Packed.run_sound table [.right 2 255] h228 n

theorem h229 : Packed.run table [.steps 64] z229 = some ⟨z230,0,64⟩ := by decide +kernel
theorem r229 (n : Nat) : run0 table (0*n+64) (z229.eval n) = some (z230.eval n) :=
  Packed.run_sound table [.steps 64] h229 n

theorem h230 : Packed.run table [.steps 64] z230 = some ⟨z231,0,64⟩ := by decide +kernel
theorem r230 (n : Nat) : run0 table (0*n+64) (z230.eval n) = some (z231.eval n) :=
  Packed.run_sound table [.steps 64] h230 n

theorem h231 : Packed.run table [.steps 64] z231 = some ⟨z232,0,64⟩ := by decide +kernel
theorem r231 (n : Nat) : run0 table (0*n+64) (z231.eval n) = some (z232.eval n) :=
  Packed.run_sound table [.steps 64] h231 n

theorem h232 : Packed.run table [.steps 58] z232 = some ⟨z233,0,58⟩ := by decide +kernel
theorem r232 (n : Nat) : run0 table (0*n+58) (z232.eval n) = some (z233.eval n) :=
  Packed.run_sound table [.steps 58] h232 n

theorem h233 : Packed.run table [.steps 33] z233 = some ⟨z234,0,33⟩ := by decide +kernel
theorem r233 (n : Nat) : run0 table (0*n+33) (z233.eval n) = some (z234.eval n) :=
  Packed.run_sound table [.steps 33] h233 n

theorem h234 : Packed.run table [.left 0 405] z234 = some ⟨z235,405,0⟩ := by decide +kernel
theorem r234 (n : Nat) : run0 table (405*n+0) (z234.eval n) = some (z235.eval n) :=
  Packed.run_sound table [.left 0 405] h234 n

theorem h235 : Packed.run table [.steps 64] z235 = some ⟨z236,0,64⟩ := by decide +kernel
theorem r235 (n : Nat) : run0 table (0*n+64) (z235.eval n) = some (z236.eval n) :=
  Packed.run_sound table [.steps 64] h235 n

theorem h236 : Packed.run table [.steps 64] z236 = some ⟨z237,0,64⟩ := by decide +kernel
theorem r236 (n : Nat) : run0 table (0*n+64) (z236.eval n) = some (z237.eval n) :=
  Packed.run_sound table [.steps 64] h236 n

theorem h237 : Packed.run table [.steps 37] z237 = some ⟨z238,0,37⟩ := by decide +kernel
theorem r237 (n : Nat) : run0 table (0*n+37) (z237.eval n) = some (z238.eval n) :=
  Packed.run_sound table [.steps 37] h237 n

theorem h238 : Packed.run table [.right 1 255] z238 = some ⟨z239,255,0⟩ := by decide +kernel
theorem r238 (n : Nat) : run0 table (255*n+0) (z238.eval n) = some (z239.eval n) :=
  Packed.run_sound table [.right 1 255] h238 n

theorem h239 : Packed.run table [.steps 64] z239 = some ⟨z240,0,64⟩ := by decide +kernel
theorem r239 (n : Nat) : run0 table (0*n+64) (z239.eval n) = some (z240.eval n) :=
  Packed.run_sound table [.steps 64] h239 n

theorem part224 (n : Nat) : run0 table (1320*n+675) (z224.eval n) = some (z240.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r224 n) (r225 n)) (affineJoin (r226 n) (r227 n))) (affineJoin (affineJoin (r228 n) (r229 n)) (affineJoin (r230 n) (r231 n)))) (affineJoin (affineJoin (affineJoin (r232 n) (r233 n)) (affineJoin (r234 n) (r235 n))) (affineJoin (affineJoin (r236 n) (r237 n)) (affineJoin (r238 n) (r239 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h224 : Packed.run table [.left 1 90] z224 = some ⟨z225,90,0⟩ := by decide +kernel
theorem r224 (n : Nat) : run0 table (90*n+0) (z224.eval n) = some (z225.eval n) :=
  Packed.run_sound table [.left 1 90] h224 n

theorem h225 : Packed.run table [.steps 33] z225 = some ⟨z226,0,33⟩ := by decide +kernel
theorem r225 (n : Nat) : run0 table (0*n+33) (z225.eval n) = some (z226.eval n) :=
  Packed.run_sound table [.steps 33] h225 n

theorem h226 : Packed.run table [.left 0 266] z226 = some ⟨z227,266,0⟩ := by decide +kernel
theorem r226 (n : Nat) : run0 table (266*n+0) (z226.eval n) = some (z227.eval n) :=
  Packed.run_sound table [.left 0 266] h226 n

theorem h227 : Packed.run table [.steps 64] z227 = some ⟨z228,0,64⟩ := by decide +kernel
theorem r227 (n : Nat) : run0 table (0*n+64) (z227.eval n) = some (z228.eval n) :=
  Packed.run_sound table [.steps 64] h227 n

theorem h228 : Packed.run table [.steps 64] z228 = some ⟨z229,0,64⟩ := by decide +kernel
theorem r228 (n : Nat) : run0 table (0*n+64) (z228.eval n) = some (z229.eval n) :=
  Packed.run_sound table [.steps 64] h228 n

theorem h229 : Packed.run table [.steps 64] z229 = some ⟨z230,0,64⟩ := by decide +kernel
theorem r229 (n : Nat) : run0 table (0*n+64) (z229.eval n) = some (z230.eval n) :=
  Packed.run_sound table [.steps 64] h229 n

theorem h230 : Packed.run table [.steps 58] z230 = some ⟨z231,0,58⟩ := by decide +kernel
theorem r230 (n : Nat) : run0 table (0*n+58) (z230.eval n) = some (z231.eval n) :=
  Packed.run_sound table [.steps 58] h230 n

theorem h231 : Packed.run table [.steps 23] z231 = some ⟨z232,0,23⟩ := by decide +kernel
theorem r231 (n : Nat) : run0 table (0*n+23) (z231.eval n) = some (z232.eval n) :=
  Packed.run_sound table [.steps 23] h231 n

theorem h232 : Packed.run table [.right 1 182] z232 = some ⟨z233,182,0⟩ := by decide +kernel
theorem r232 (n : Nat) : run0 table (182*n+0) (z232.eval n) = some (z233.eval n) :=
  Packed.run_sound table [.right 1 182] h232 n

theorem h233 : Packed.run table [.steps 23] z233 = some ⟨z234,0,23⟩ := by decide +kernel
theorem r233 (n : Nat) : run0 table (0*n+23) (z233.eval n) = some (z234.eval n) :=
  Packed.run_sound table [.steps 23] h233 n

theorem h234 : Packed.run table [.right 1 50] z234 = some ⟨z235,50,0⟩ := by decide +kernel
theorem r234 (n : Nat) : run0 table (50*n+0) (z234.eval n) = some (z235.eval n) :=
  Packed.run_sound table [.right 1 50] h234 n

theorem h235 : Packed.run table [.steps 64] z235 = some ⟨z236,0,64⟩ := by decide +kernel
theorem r235 (n : Nat) : run0 table (0*n+64) (z235.eval n) = some (z236.eval n) :=
  Packed.run_sound table [.steps 64] h235 n

theorem h236 : Packed.run table [.left 1 90] z236 = some ⟨z237,90,0⟩ := by decide +kernel
theorem r236 (n : Nat) : run0 table (90*n+0) (z236.eval n) = some (z237.eval n) :=
  Packed.run_sound table [.left 1 90] h236 n

theorem h237 : Packed.run table [.steps 33] z237 = some ⟨z238,0,33⟩ := by decide +kernel
theorem r237 (n : Nat) : run0 table (0*n+33) (z237.eval n) = some (z238.eval n) :=
  Packed.run_sound table [.steps 33] h237 n

theorem h238 : Packed.run table [.left 0 266] z238 = some ⟨z239,266,0⟩ := by decide +kernel
theorem r238 (n : Nat) : run0 table (266*n+0) (z238.eval n) = some (z239.eval n) :=
  Packed.run_sound table [.left 0 266] h238 n

theorem h239 : Packed.run table [.steps 64] z239 = some ⟨z240,0,64⟩ := by decide +kernel
theorem r239 (n : Nat) : run0 table (0*n+64) (z239.eval n) = some (z240.eval n) :=
  Packed.run_sound table [.steps 64] h239 n

theorem part224 (n : Nat) : run0 table (944*n+490) (z224.eval n) = some (z240.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r224 n) (r225 n)) (affineJoin (r226 n) (r227 n))) (affineJoin (affineJoin (r228 n) (r229 n)) (affineJoin (r230 n) (r231 n)))) (affineJoin (affineJoin (affineJoin (r232 n) (r233 n)) (affineJoin (r234 n) (r235 n))) (affineJoin (affineJoin (r236 n) (r237 n)) (affineJoin (r238 n) (r239 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

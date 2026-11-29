import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h64 : Packed.run table [.steps 31] z64 = some ⟨z65,0,31⟩ := by decide +kernel
theorem r64 (n : Nat) : run0 table (0*n+31) (z64.eval n) = some (z65.eval n) :=
  Packed.run_sound table [.steps 31] h64 n

theorem h65 : Packed.run table [.right 1 182] z65 = some ⟨z66,182,0⟩ := by decide +kernel
theorem r65 (n : Nat) : run0 table (182*n+0) (z65.eval n) = some (z66.eval n) :=
  Packed.run_sound table [.right 1 182] h65 n

theorem h66 : Packed.run table [.steps 23] z66 = some ⟨z67,0,23⟩ := by decide +kernel
theorem r66 (n : Nat) : run0 table (0*n+23) (z66.eval n) = some (z67.eval n) :=
  Packed.run_sound table [.steps 23] h66 n

theorem h67 : Packed.run table [.right 1 50] z67 = some ⟨z68,50,0⟩ := by decide +kernel
theorem r67 (n : Nat) : run0 table (50*n+0) (z67.eval n) = some (z68.eval n) :=
  Packed.run_sound table [.right 1 50] h67 n

theorem h68 : Packed.run table [.steps 64] z68 = some ⟨z69,0,64⟩ := by decide +kernel
theorem r68 (n : Nat) : run0 table (0*n+64) (z68.eval n) = some (z69.eval n) :=
  Packed.run_sound table [.steps 64] h68 n

theorem h69 : Packed.run table [.steps 28] z69 = some ⟨z70,0,28⟩ := by decide +kernel
theorem r69 (n : Nat) : run0 table (0*n+28) (z69.eval n) = some (z70.eval n) :=
  Packed.run_sound table [.steps 28] h69 n

theorem h70 : Packed.run table [.left 1 90] z70 = some ⟨z71,90,0⟩ := by decide +kernel
theorem r70 (n : Nat) : run0 table (90*n+0) (z70.eval n) = some (z71.eval n) :=
  Packed.run_sound table [.left 1 90] h70 n

theorem h71 : Packed.run table [.steps 33] z71 = some ⟨z72,0,33⟩ := by decide +kernel
theorem r71 (n : Nat) : run0 table (0*n+33) (z71.eval n) = some (z72.eval n) :=
  Packed.run_sound table [.steps 33] h71 n

theorem h72 : Packed.run table [.left 0 266] z72 = some ⟨z73,266,0⟩ := by decide +kernel
theorem r72 (n : Nat) : run0 table (266*n+0) (z72.eval n) = some (z73.eval n) :=
  Packed.run_sound table [.left 0 266] h72 n

theorem h73 : Packed.run table [.steps 64] z73 = some ⟨z74,0,64⟩ := by decide +kernel
theorem r73 (n : Nat) : run0 table (0*n+64) (z73.eval n) = some (z74.eval n) :=
  Packed.run_sound table [.steps 64] h73 n

theorem h74 : Packed.run table [.steps 64] z74 = some ⟨z75,0,64⟩ := by decide +kernel
theorem r74 (n : Nat) : run0 table (0*n+64) (z74.eval n) = some (z75.eval n) :=
  Packed.run_sound table [.steps 64] h74 n

theorem h75 : Packed.run table [.steps 49] z75 = some ⟨z76,0,49⟩ := by decide +kernel
theorem r75 (n : Nat) : run0 table (0*n+49) (z75.eval n) = some (z76.eval n) :=
  Packed.run_sound table [.steps 49] h75 n

theorem h76 : Packed.run table [.right 1 182] z76 = some ⟨z77,182,0⟩ := by decide +kernel
theorem r76 (n : Nat) : run0 table (182*n+0) (z76.eval n) = some (z77.eval n) :=
  Packed.run_sound table [.right 1 182] h76 n

theorem h77 : Packed.run table [.steps 23] z77 = some ⟨z78,0,23⟩ := by decide +kernel
theorem r77 (n : Nat) : run0 table (0*n+23) (z77.eval n) = some (z78.eval n) :=
  Packed.run_sound table [.steps 23] h77 n

theorem h78 : Packed.run table [.right 1 50] z78 = some ⟨z79,50,0⟩ := by decide +kernel
theorem r78 (n : Nat) : run0 table (50*n+0) (z78.eval n) = some (z79.eval n) :=
  Packed.run_sound table [.right 1 50] h78 n

theorem h79 : Packed.run table [.steps 46] z79 = some ⟨z80,0,46⟩ := by decide +kernel
theorem r79 (n : Nat) : run0 table (0*n+46) (z79.eval n) = some (z80.eval n) :=
  Packed.run_sound table [.steps 46] h79 n

theorem part64 (n : Nat) : run0 table (820*n+425) (z64.eval n) = some (z80.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r64 n) (r65 n)) (affineJoin (r66 n) (r67 n))) (affineJoin (affineJoin (r68 n) (r69 n)) (affineJoin (r70 n) (r71 n)))) (affineJoin (affineJoin (affineJoin (r72 n) (r73 n)) (affineJoin (r74 n) (r75 n))) (affineJoin (affineJoin (r76 n) (r77 n)) (affineJoin (r78 n) (r79 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

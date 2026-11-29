import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1120 : Packed.run table [.steps 29] z1120 = some ⟨z1121,0,29⟩ := by decide +kernel
theorem r1120 (n : Nat) : run0 table (0*n+29) (z1120.eval n) = some (z1121.eval n) :=
  Packed.run_sound table [.steps 29] h1120 n

theorem h1121 : Packed.run table [.right 1 182] z1121 = some ⟨z1122,182,0⟩ := by decide +kernel
theorem r1121 (n : Nat) : run0 table (182*n+0) (z1121.eval n) = some (z1122.eval n) :=
  Packed.run_sound table [.right 1 182] h1121 n

theorem h1122 : Packed.run table [.steps 23] z1122 = some ⟨z1123,0,23⟩ := by decide +kernel
theorem r1122 (n : Nat) : run0 table (0*n+23) (z1122.eval n) = some (z1123.eval n) :=
  Packed.run_sound table [.steps 23] h1122 n

theorem h1123 : Packed.run table [.right 1 50] z1123 = some ⟨z1124,50,0⟩ := by decide +kernel
theorem r1123 (n : Nat) : run0 table (50*n+0) (z1123.eval n) = some (z1124.eval n) :=
  Packed.run_sound table [.right 1 50] h1123 n

theorem h1124 : Packed.run table [.steps 64] z1124 = some ⟨z1125,0,64⟩ := by decide +kernel
theorem r1124 (n : Nat) : run0 table (0*n+64) (z1124.eval n) = some (z1125.eval n) :=
  Packed.run_sound table [.steps 64] h1124 n

theorem h1125 : Packed.run table [.steps 64] z1125 = some ⟨z1126,0,64⟩ := by decide +kernel
theorem r1125 (n : Nat) : run0 table (0*n+64) (z1125.eval n) = some (z1126.eval n) :=
  Packed.run_sound table [.steps 64] h1125 n

theorem h1126 : Packed.run table [.steps 64] z1126 = some ⟨z1127,0,64⟩ := by decide +kernel
theorem r1126 (n : Nat) : run0 table (0*n+64) (z1126.eval n) = some (z1127.eval n) :=
  Packed.run_sound table [.steps 64] h1126 n

theorem h1127 : Packed.run table [.steps 26] z1127 = some ⟨z1128,0,26⟩ := by decide +kernel
theorem r1127 (n : Nat) : run0 table (0*n+26) (z1127.eval n) = some (z1128.eval n) :=
  Packed.run_sound table [.steps 26] h1127 n

theorem h1128 : Packed.run table [.left 1 90] z1128 = some ⟨z1129,90,0⟩ := by decide +kernel
theorem r1128 (n : Nat) : run0 table (90*n+0) (z1128.eval n) = some (z1129.eval n) :=
  Packed.run_sound table [.left 1 90] h1128 n

theorem h1129 : Packed.run table [.steps 33] z1129 = some ⟨z1130,0,33⟩ := by decide +kernel
theorem r1129 (n : Nat) : run0 table (0*n+33) (z1129.eval n) = some (z1130.eval n) :=
  Packed.run_sound table [.steps 33] h1129 n

theorem h1130 : Packed.run table [.left 0 266] z1130 = some ⟨z1131,266,0⟩ := by decide +kernel
theorem r1130 (n : Nat) : run0 table (266*n+0) (z1130.eval n) = some (z1131.eval n) :=
  Packed.run_sound table [.left 0 266] h1130 n

theorem h1131 : Packed.run table [.steps 64] z1131 = some ⟨z1132,0,64⟩ := by decide +kernel
theorem r1131 (n : Nat) : run0 table (0*n+64) (z1131.eval n) = some (z1132.eval n) :=
  Packed.run_sound table [.steps 64] h1131 n

theorem h1132 : Packed.run table [.steps 64] z1132 = some ⟨z1133,0,64⟩ := by decide +kernel
theorem r1132 (n : Nat) : run0 table (0*n+64) (z1132.eval n) = some (z1133.eval n) :=
  Packed.run_sound table [.steps 64] h1132 n

theorem h1133 : Packed.run table [.steps 64] z1133 = some ⟨z1134,0,64⟩ := by decide +kernel
theorem r1133 (n : Nat) : run0 table (0*n+64) (z1133.eval n) = some (z1134.eval n) :=
  Packed.run_sound table [.steps 64] h1133 n

theorem h1134 : Packed.run table [.steps 58] z1134 = some ⟨z1135,0,58⟩ := by decide +kernel
theorem r1134 (n : Nat) : run0 table (0*n+58) (z1134.eval n) = some (z1135.eval n) :=
  Packed.run_sound table [.steps 58] h1134 n

theorem h1135 : Packed.run table [.steps 64] z1135 = some ⟨z1136,0,64⟩ := by decide +kernel
theorem r1135 (n : Nat) : run0 table (0*n+64) (z1135.eval n) = some (z1136.eval n) :=
  Packed.run_sound table [.steps 64] h1135 n

theorem part1120 (n : Nat) : run0 table (588*n+617) (z1120.eval n) = some (z1136.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1120 n) (r1121 n)) (affineJoin (r1122 n) (r1123 n))) (affineJoin (affineJoin (r1124 n) (r1125 n)) (affineJoin (r1126 n) (r1127 n)))) (affineJoin (affineJoin (affineJoin (r1128 n) (r1129 n)) (affineJoin (r1130 n) (r1131 n))) (affineJoin (affineJoin (r1132 n) (r1133 n)) (affineJoin (r1134 n) (r1135 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

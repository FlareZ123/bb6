import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1136 : Packed.run table [.steps 64] z1136 = some ⟨z1137,0,64⟩ := by decide +kernel
theorem r1136 (n : Nat) : run0 table (0*n+64) (z1136.eval n) = some (z1137.eval n) :=
  Packed.run_sound table [.steps 64] h1136 n

theorem h1137 : Packed.run table [.steps 64] z1137 = some ⟨z1138,0,64⟩ := by decide +kernel
theorem r1137 (n : Nat) : run0 table (0*n+64) (z1137.eval n) = some (z1138.eval n) :=
  Packed.run_sound table [.steps 64] h1137 n

theorem h1138 : Packed.run table [.steps 58] z1138 = some ⟨z1139,0,58⟩ := by decide +kernel
theorem r1138 (n : Nat) : run0 table (0*n+58) (z1138.eval n) = some (z1139.eval n) :=
  Packed.run_sound table [.steps 58] h1138 n

theorem h1139 : Packed.run table [.steps 64] z1139 = some ⟨z1140,0,64⟩ := by decide +kernel
theorem r1139 (n : Nat) : run0 table (0*n+64) (z1139.eval n) = some (z1140.eval n) :=
  Packed.run_sound table [.steps 64] h1139 n

theorem h1140 : Packed.run table [.steps 43] z1140 = some ⟨z1141,0,43⟩ := by decide +kernel
theorem r1140 (n : Nat) : run0 table (0*n+43) (z1140.eval n) = some (z1141.eval n) :=
  Packed.run_sound table [.steps 43] h1140 n

theorem h1141 : Packed.run table [.right 1 182] z1141 = some ⟨z1142,182,0⟩ := by decide +kernel
theorem r1141 (n : Nat) : run0 table (182*n+0) (z1141.eval n) = some (z1142.eval n) :=
  Packed.run_sound table [.right 1 182] h1141 n

theorem h1142 : Packed.run table [.steps 23] z1142 = some ⟨z1143,0,23⟩ := by decide +kernel
theorem r1142 (n : Nat) : run0 table (0*n+23) (z1142.eval n) = some (z1143.eval n) :=
  Packed.run_sound table [.steps 23] h1142 n

theorem h1143 : Packed.run table [.right 1 50] z1143 = some ⟨z1144,50,0⟩ := by decide +kernel
theorem r1143 (n : Nat) : run0 table (50*n+0) (z1143.eval n) = some (z1144.eval n) :=
  Packed.run_sound table [.right 1 50] h1143 n

theorem h1144 : Packed.run table [.steps 64] z1144 = some ⟨z1145,0,64⟩ := by decide +kernel
theorem r1144 (n : Nat) : run0 table (0*n+64) (z1144.eval n) = some (z1145.eval n) :=
  Packed.run_sound table [.steps 64] h1144 n

theorem h1145 : Packed.run table [.steps 64] z1145 = some ⟨z1146,0,64⟩ := by decide +kernel
theorem r1145 (n : Nat) : run0 table (0*n+64) (z1145.eval n) = some (z1146.eval n) :=
  Packed.run_sound table [.steps 64] h1145 n

theorem h1146 : Packed.run table [.steps 44] z1146 = some ⟨z1147,0,44⟩ := by decide +kernel
theorem r1146 (n : Nat) : run0 table (0*n+44) (z1146.eval n) = some (z1147.eval n) :=
  Packed.run_sound table [.steps 44] h1146 n

theorem h1147 : Packed.run table [.left 1 90] z1147 = some ⟨z1148,90,0⟩ := by decide +kernel
theorem r1147 (n : Nat) : run0 table (90*n+0) (z1147.eval n) = some (z1148.eval n) :=
  Packed.run_sound table [.left 1 90] h1147 n

theorem h1148 : Packed.run table [.steps 33] z1148 = some ⟨z1149,0,33⟩ := by decide +kernel
theorem r1148 (n : Nat) : run0 table (0*n+33) (z1148.eval n) = some (z1149.eval n) :=
  Packed.run_sound table [.steps 33] h1148 n

theorem h1149 : Packed.run table [.left 0 266] z1149 = some ⟨z1150,266,0⟩ := by decide +kernel
theorem r1149 (n : Nat) : run0 table (266*n+0) (z1149.eval n) = some (z1150.eval n) :=
  Packed.run_sound table [.left 0 266] h1149 n

theorem h1150 : Packed.run table [.steps 64] z1150 = some ⟨z1151,0,64⟩ := by decide +kernel
theorem r1150 (n : Nat) : run0 table (0*n+64) (z1150.eval n) = some (z1151.eval n) :=
  Packed.run_sound table [.steps 64] h1150 n

theorem h1151 : Packed.run table [.steps 64] z1151 = some ⟨z1152,0,64⟩ := by decide +kernel
theorem r1151 (n : Nat) : run0 table (0*n+64) (z1151.eval n) = some (z1152.eval n) :=
  Packed.run_sound table [.steps 64] h1151 n

theorem part1136 (n : Nat) : run0 table (588*n+649) (z1136.eval n) = some (z1152.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1136 n) (r1137 n)) (affineJoin (r1138 n) (r1139 n))) (affineJoin (affineJoin (r1140 n) (r1141 n)) (affineJoin (r1142 n) (r1143 n)))) (affineJoin (affineJoin (affineJoin (r1144 n) (r1145 n)) (affineJoin (r1146 n) (r1147 n))) (affineJoin (affineJoin (r1148 n) (r1149 n)) (affineJoin (r1150 n) (r1151 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

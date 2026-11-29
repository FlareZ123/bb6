import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1088 : Packed.run table [.left 1 90] z1088 = some ⟨z1089,90,0⟩ := by decide +kernel
theorem r1088 (n : Nat) : run0 table (90*n+0) (z1088.eval n) = some (z1089.eval n) :=
  Packed.run_sound table [.left 1 90] h1088 n

theorem h1089 : Packed.run table [.steps 33] z1089 = some ⟨z1090,0,33⟩ := by decide +kernel
theorem r1089 (n : Nat) : run0 table (0*n+33) (z1089.eval n) = some (z1090.eval n) :=
  Packed.run_sound table [.steps 33] h1089 n

theorem h1090 : Packed.run table [.left 0 266] z1090 = some ⟨z1091,266,0⟩ := by decide +kernel
theorem r1090 (n : Nat) : run0 table (266*n+0) (z1090.eval n) = some (z1091.eval n) :=
  Packed.run_sound table [.left 0 266] h1090 n

theorem h1091 : Packed.run table [.steps 64] z1091 = some ⟨z1092,0,64⟩ := by decide +kernel
theorem r1091 (n : Nat) : run0 table (0*n+64) (z1091.eval n) = some (z1092.eval n) :=
  Packed.run_sound table [.steps 64] h1091 n

theorem h1092 : Packed.run table [.steps 64] z1092 = some ⟨z1093,0,64⟩ := by decide +kernel
theorem r1092 (n : Nat) : run0 table (0*n+64) (z1092.eval n) = some (z1093.eval n) :=
  Packed.run_sound table [.steps 64] h1092 n

theorem h1093 : Packed.run table [.steps 64] z1093 = some ⟨z1094,0,64⟩ := by decide +kernel
theorem r1093 (n : Nat) : run0 table (0*n+64) (z1093.eval n) = some (z1094.eval n) :=
  Packed.run_sound table [.steps 64] h1093 n

theorem h1094 : Packed.run table [.steps 58] z1094 = some ⟨z1095,0,58⟩ := by decide +kernel
theorem r1094 (n : Nat) : run0 table (0*n+58) (z1094.eval n) = some (z1095.eval n) :=
  Packed.run_sound table [.steps 58] h1094 n

theorem h1095 : Packed.run table [.steps 64] z1095 = some ⟨z1096,0,64⟩ := by decide +kernel
theorem r1095 (n : Nat) : run0 table (0*n+64) (z1095.eval n) = some (z1096.eval n) :=
  Packed.run_sound table [.steps 64] h1095 n

theorem h1096 : Packed.run table [.steps 64] z1096 = some ⟨z1097,0,64⟩ := by decide +kernel
theorem r1096 (n : Nat) : run0 table (0*n+64) (z1096.eval n) = some (z1097.eval n) :=
  Packed.run_sound table [.steps 64] h1096 n

theorem h1097 : Packed.run table [.steps 64] z1097 = some ⟨z1098,0,64⟩ := by decide +kernel
theorem r1097 (n : Nat) : run0 table (0*n+64) (z1097.eval n) = some (z1098.eval n) :=
  Packed.run_sound table [.steps 64] h1097 n

theorem h1098 : Packed.run table [.steps 58] z1098 = some ⟨z1099,0,58⟩ := by decide +kernel
theorem r1098 (n : Nat) : run0 table (0*n+58) (z1098.eval n) = some (z1099.eval n) :=
  Packed.run_sound table [.steps 58] h1098 n

theorem h1099 : Packed.run table [.steps 64] z1099 = some ⟨z1100,0,64⟩ := by decide +kernel
theorem r1099 (n : Nat) : run0 table (0*n+64) (z1099.eval n) = some (z1100.eval n) :=
  Packed.run_sound table [.steps 64] h1099 n

theorem h1100 : Packed.run table [.steps 64] z1100 = some ⟨z1101,0,64⟩ := by decide +kernel
theorem r1100 (n : Nat) : run0 table (0*n+64) (z1100.eval n) = some (z1101.eval n) :=
  Packed.run_sound table [.steps 64] h1100 n

theorem h1101 : Packed.run table [.steps 23] z1101 = some ⟨z1102,0,23⟩ := by decide +kernel
theorem r1101 (n : Nat) : run0 table (0*n+23) (z1101.eval n) = some (z1102.eval n) :=
  Packed.run_sound table [.steps 23] h1101 n

theorem h1102 : Packed.run table [.right 1 182] z1102 = some ⟨z1103,182,0⟩ := by decide +kernel
theorem r1102 (n : Nat) : run0 table (182*n+0) (z1102.eval n) = some (z1103.eval n) :=
  Packed.run_sound table [.right 1 182] h1102 n

theorem h1103 : Packed.run table [.steps 23] z1103 = some ⟨z1104,0,23⟩ := by decide +kernel
theorem r1103 (n : Nat) : run0 table (0*n+23) (z1103.eval n) = some (z1104.eval n) :=
  Packed.run_sound table [.steps 23] h1103 n

theorem part1088 (n : Nat) : run0 table (538*n+707) (z1088.eval n) = some (z1104.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1088 n) (r1089 n)) (affineJoin (r1090 n) (r1091 n))) (affineJoin (affineJoin (r1092 n) (r1093 n)) (affineJoin (r1094 n) (r1095 n)))) (affineJoin (affineJoin (affineJoin (r1096 n) (r1097 n)) (affineJoin (r1098 n) (r1099 n))) (affineJoin (affineJoin (r1100 n) (r1101 n)) (affineJoin (r1102 n) (r1103 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

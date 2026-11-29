import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1152 : Packed.run table [.steps 64] z1152 = some ⟨z1153,0,64⟩ := by decide +kernel
theorem r1152 (n : Nat) : run0 table (0*n+64) (z1152.eval n) = some (z1153.eval n) :=
  Packed.run_sound table [.steps 64] h1152 n

theorem h1153 : Packed.run table [.steps 58] z1153 = some ⟨z1154,0,58⟩ := by decide +kernel
theorem r1153 (n : Nat) : run0 table (0*n+58) (z1153.eval n) = some (z1154.eval n) :=
  Packed.run_sound table [.steps 58] h1153 n

theorem h1154 : Packed.run table [.steps 64] z1154 = some ⟨z1155,0,64⟩ := by decide +kernel
theorem r1154 (n : Nat) : run0 table (0*n+64) (z1154.eval n) = some (z1155.eval n) :=
  Packed.run_sound table [.steps 64] h1154 n

theorem h1155 : Packed.run table [.steps 64] z1155 = some ⟨z1156,0,64⟩ := by decide +kernel
theorem r1155 (n : Nat) : run0 table (0*n+64) (z1155.eval n) = some (z1156.eval n) :=
  Packed.run_sound table [.steps 64] h1155 n

theorem h1156 : Packed.run table [.steps 64] z1156 = some ⟨z1157,0,64⟩ := by decide +kernel
theorem r1156 (n : Nat) : run0 table (0*n+64) (z1156.eval n) = some (z1157.eval n) :=
  Packed.run_sound table [.steps 64] h1156 n

theorem h1157 : Packed.run table [.steps 58] z1157 = some ⟨z1158,0,58⟩ := by decide +kernel
theorem r1157 (n : Nat) : run0 table (0*n+58) (z1157.eval n) = some (z1158.eval n) :=
  Packed.run_sound table [.steps 58] h1157 n

theorem h1158 : Packed.run table [.steps 64] z1158 = some ⟨z1159,0,64⟩ := by decide +kernel
theorem r1158 (n : Nat) : run0 table (0*n+64) (z1158.eval n) = some (z1159.eval n) :=
  Packed.run_sound table [.steps 64] h1158 n

theorem h1159 : Packed.run table [.steps 64] z1159 = some ⟨z1160,0,64⟩ := by decide +kernel
theorem r1159 (n : Nat) : run0 table (0*n+64) (z1159.eval n) = some (z1160.eval n) :=
  Packed.run_sound table [.steps 64] h1159 n

theorem h1160 : Packed.run table [.steps 64] z1160 = some ⟨z1161,0,64⟩ := by decide +kernel
theorem r1160 (n : Nat) : run0 table (0*n+64) (z1160.eval n) = some (z1161.eval n) :=
  Packed.run_sound table [.steps 64] h1160 n

theorem h1161 : Packed.run table [.steps 26] z1161 = some ⟨z1162,0,26⟩ := by decide +kernel
theorem r1161 (n : Nat) : run0 table (0*n+26) (z1161.eval n) = some (z1162.eval n) :=
  Packed.run_sound table [.steps 26] h1161 n

theorem part1152 (n : Nat) : run0 table (0*n+590) (z1152.eval n) = some (z1162.eval n) :=
  (affineJoin (affineJoin (affineJoin (r1152 n) (r1153 n)) (affineJoin (r1154 n) (affineJoin (r1155 n) (r1156 n)))) (affineJoin (affineJoin (r1157 n) (r1158 n)) (affineJoin (r1159 n) (affineJoin (r1160 n) (r1161 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

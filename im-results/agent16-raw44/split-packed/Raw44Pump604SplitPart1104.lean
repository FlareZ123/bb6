import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1104 : Packed.run table [.right 1 50] z1104 = some ⟨z1105,50,0⟩ := by decide +kernel
theorem r1104 (n : Nat) : run0 table (50*n+0) (z1104.eval n) = some (z1105.eval n) :=
  Packed.run_sound table [.right 1 50] h1104 n

theorem h1105 : Packed.run table [.steps 64] z1105 = some ⟨z1106,0,64⟩ := by decide +kernel
theorem r1105 (n : Nat) : run0 table (0*n+64) (z1105.eval n) = some (z1106.eval n) :=
  Packed.run_sound table [.steps 64] h1105 n

theorem h1106 : Packed.run table [.steps 64] z1106 = some ⟨z1107,0,64⟩ := by decide +kernel
theorem r1106 (n : Nat) : run0 table (0*n+64) (z1106.eval n) = some (z1107.eval n) :=
  Packed.run_sound table [.steps 64] h1106 n

theorem h1107 : Packed.run table [.steps 34] z1107 = some ⟨z1108,0,34⟩ := by decide +kernel
theorem r1107 (n : Nat) : run0 table (0*n+34) (z1107.eval n) = some (z1108.eval n) :=
  Packed.run_sound table [.steps 34] h1107 n

theorem h1108 : Packed.run table [.left 1 90] z1108 = some ⟨z1109,90,0⟩ := by decide +kernel
theorem r1108 (n : Nat) : run0 table (90*n+0) (z1108.eval n) = some (z1109.eval n) :=
  Packed.run_sound table [.left 1 90] h1108 n

theorem h1109 : Packed.run table [.steps 33] z1109 = some ⟨z1110,0,33⟩ := by decide +kernel
theorem r1109 (n : Nat) : run0 table (0*n+33) (z1109.eval n) = some (z1110.eval n) :=
  Packed.run_sound table [.steps 33] h1109 n

theorem h1110 : Packed.run table [.left 0 266] z1110 = some ⟨z1111,266,0⟩ := by decide +kernel
theorem r1110 (n : Nat) : run0 table (266*n+0) (z1110.eval n) = some (z1111.eval n) :=
  Packed.run_sound table [.left 0 266] h1110 n

theorem h1111 : Packed.run table [.steps 64] z1111 = some ⟨z1112,0,64⟩ := by decide +kernel
theorem r1111 (n : Nat) : run0 table (0*n+64) (z1111.eval n) = some (z1112.eval n) :=
  Packed.run_sound table [.steps 64] h1111 n

theorem h1112 : Packed.run table [.steps 64] z1112 = some ⟨z1113,0,64⟩ := by decide +kernel
theorem r1112 (n : Nat) : run0 table (0*n+64) (z1112.eval n) = some (z1113.eval n) :=
  Packed.run_sound table [.steps 64] h1112 n

theorem h1113 : Packed.run table [.steps 64] z1113 = some ⟨z1114,0,64⟩ := by decide +kernel
theorem r1113 (n : Nat) : run0 table (0*n+64) (z1113.eval n) = some (z1114.eval n) :=
  Packed.run_sound table [.steps 64] h1113 n

theorem h1114 : Packed.run table [.steps 58] z1114 = some ⟨z1115,0,58⟩ := by decide +kernel
theorem r1114 (n : Nat) : run0 table (0*n+58) (z1114.eval n) = some (z1115.eval n) :=
  Packed.run_sound table [.steps 58] h1114 n

theorem h1115 : Packed.run table [.steps 64] z1115 = some ⟨z1116,0,64⟩ := by decide +kernel
theorem r1115 (n : Nat) : run0 table (0*n+64) (z1115.eval n) = some (z1116.eval n) :=
  Packed.run_sound table [.steps 64] h1115 n

theorem h1116 : Packed.run table [.steps 64] z1116 = some ⟨z1117,0,64⟩ := by decide +kernel
theorem r1116 (n : Nat) : run0 table (0*n+64) (z1116.eval n) = some (z1117.eval n) :=
  Packed.run_sound table [.steps 64] h1116 n

theorem h1117 : Packed.run table [.steps 64] z1117 = some ⟨z1118,0,64⟩ := by decide +kernel
theorem r1117 (n : Nat) : run0 table (0*n+64) (z1117.eval n) = some (z1118.eval n) :=
  Packed.run_sound table [.steps 64] h1117 n

theorem h1118 : Packed.run table [.steps 58] z1118 = some ⟨z1119,0,58⟩ := by decide +kernel
theorem r1118 (n : Nat) : run0 table (0*n+58) (z1118.eval n) = some (z1119.eval n) :=
  Packed.run_sound table [.steps 58] h1118 n

theorem h1119 : Packed.run table [.steps 64] z1119 = some ⟨z1120,0,64⟩ := by decide +kernel
theorem r1119 (n : Nat) : run0 table (0*n+64) (z1119.eval n) = some (z1120.eval n) :=
  Packed.run_sound table [.steps 64] h1119 n

theorem part1104 (n : Nat) : run0 table (406*n+759) (z1104.eval n) = some (z1120.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1104 n) (r1105 n)) (affineJoin (r1106 n) (r1107 n))) (affineJoin (affineJoin (r1108 n) (r1109 n)) (affineJoin (r1110 n) (r1111 n)))) (affineJoin (affineJoin (affineJoin (r1112 n) (r1113 n)) (affineJoin (r1114 n) (r1115 n))) (affineJoin (affineJoin (r1116 n) (r1117 n)) (affineJoin (r1118 n) (r1119 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

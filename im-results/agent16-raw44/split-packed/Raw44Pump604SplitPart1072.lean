import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1072 : Packed.run table [.left 0 266] z1072 = some ⟨z1073,266,0⟩ := by decide +kernel
theorem r1072 (n : Nat) : run0 table (266*n+0) (z1072.eval n) = some (z1073.eval n) :=
  Packed.run_sound table [.left 0 266] h1072 n

theorem h1073 : Packed.run table [.steps 64] z1073 = some ⟨z1074,0,64⟩ := by decide +kernel
theorem r1073 (n : Nat) : run0 table (0*n+64) (z1073.eval n) = some (z1074.eval n) :=
  Packed.run_sound table [.steps 64] h1073 n

theorem h1074 : Packed.run table [.steps 64] z1074 = some ⟨z1075,0,64⟩ := by decide +kernel
theorem r1074 (n : Nat) : run0 table (0*n+64) (z1074.eval n) = some (z1075.eval n) :=
  Packed.run_sound table [.steps 64] h1074 n

theorem h1075 : Packed.run table [.steps 64] z1075 = some ⟨z1076,0,64⟩ := by decide +kernel
theorem r1075 (n : Nat) : run0 table (0*n+64) (z1075.eval n) = some (z1076.eval n) :=
  Packed.run_sound table [.steps 64] h1075 n

theorem h1076 : Packed.run table [.steps 58] z1076 = some ⟨z1077,0,58⟩ := by decide +kernel
theorem r1076 (n : Nat) : run0 table (0*n+58) (z1076.eval n) = some (z1077.eval n) :=
  Packed.run_sound table [.steps 58] h1076 n

theorem h1077 : Packed.run table [.steps 64] z1077 = some ⟨z1078,0,64⟩ := by decide +kernel
theorem r1077 (n : Nat) : run0 table (0*n+64) (z1077.eval n) = some (z1078.eval n) :=
  Packed.run_sound table [.steps 64] h1077 n

theorem h1078 : Packed.run table [.steps 64] z1078 = some ⟨z1079,0,64⟩ := by decide +kernel
theorem r1078 (n : Nat) : run0 table (0*n+64) (z1078.eval n) = some (z1079.eval n) :=
  Packed.run_sound table [.steps 64] h1078 n

theorem h1079 : Packed.run table [.steps 64] z1079 = some ⟨z1080,0,64⟩ := by decide +kernel
theorem r1079 (n : Nat) : run0 table (0*n+64) (z1079.eval n) = some (z1080.eval n) :=
  Packed.run_sound table [.steps 64] h1079 n

theorem h1080 : Packed.run table [.steps 58] z1080 = some ⟨z1081,0,58⟩ := by decide +kernel
theorem r1080 (n : Nat) : run0 table (0*n+58) (z1080.eval n) = some (z1081.eval n) :=
  Packed.run_sound table [.steps 58] h1080 n

theorem h1081 : Packed.run table [.steps 61] z1081 = some ⟨z1082,0,61⟩ := by decide +kernel
theorem r1081 (n : Nat) : run0 table (0*n+61) (z1081.eval n) = some (z1082.eval n) :=
  Packed.run_sound table [.steps 61] h1081 n

theorem h1082 : Packed.run table [.right 1 182] z1082 = some ⟨z1083,182,0⟩ := by decide +kernel
theorem r1082 (n : Nat) : run0 table (182*n+0) (z1082.eval n) = some (z1083.eval n) :=
  Packed.run_sound table [.right 1 182] h1082 n

theorem h1083 : Packed.run table [.steps 23] z1083 = some ⟨z1084,0,23⟩ := by decide +kernel
theorem r1083 (n : Nat) : run0 table (0*n+23) (z1083.eval n) = some (z1084.eval n) :=
  Packed.run_sound table [.steps 23] h1083 n

theorem h1084 : Packed.run table [.right 1 50] z1084 = some ⟨z1085,50,0⟩ := by decide +kernel
theorem r1084 (n : Nat) : run0 table (50*n+0) (z1084.eval n) = some (z1085.eval n) :=
  Packed.run_sound table [.right 1 50] h1084 n

theorem h1085 : Packed.run table [.steps 64] z1085 = some ⟨z1086,0,64⟩ := by decide +kernel
theorem r1085 (n : Nat) : run0 table (0*n+64) (z1085.eval n) = some (z1086.eval n) :=
  Packed.run_sound table [.steps 64] h1085 n

theorem h1086 : Packed.run table [.steps 64] z1086 = some ⟨z1087,0,64⟩ := by decide +kernel
theorem r1086 (n : Nat) : run0 table (0*n+64) (z1086.eval n) = some (z1087.eval n) :=
  Packed.run_sound table [.steps 64] h1086 n

theorem h1087 : Packed.run table [.steps 30] z1087 = some ⟨z1088,0,30⟩ := by decide +kernel
theorem r1087 (n : Nat) : run0 table (0*n+30) (z1087.eval n) = some (z1088.eval n) :=
  Packed.run_sound table [.steps 30] h1087 n

theorem part1072 (n : Nat) : run0 table (498*n+742) (z1072.eval n) = some (z1088.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1072 n) (r1073 n)) (affineJoin (r1074 n) (r1075 n))) (affineJoin (affineJoin (r1076 n) (r1077 n)) (affineJoin (r1078 n) (r1079 n)))) (affineJoin (affineJoin (affineJoin (r1080 n) (r1081 n)) (affineJoin (r1082 n) (r1083 n))) (affineJoin (affineJoin (r1084 n) (r1085 n)) (affineJoin (r1086 n) (r1087 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

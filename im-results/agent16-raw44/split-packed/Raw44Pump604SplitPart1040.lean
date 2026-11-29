import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1040 : Packed.run table [.steps 58] z1040 = some ⟨z1041,0,58⟩ := by decide +kernel
theorem r1040 (n : Nat) : run0 table (0*n+58) (z1040.eval n) = some (z1041.eval n) :=
  Packed.run_sound table [.steps 58] h1040 n

theorem h1041 : Packed.run table [.steps 64] z1041 = some ⟨z1042,0,64⟩ := by decide +kernel
theorem r1041 (n : Nat) : run0 table (0*n+64) (z1041.eval n) = some (z1042.eval n) :=
  Packed.run_sound table [.steps 64] h1041 n

theorem h1042 : Packed.run table [.steps 64] z1042 = some ⟨z1043,0,64⟩ := by decide +kernel
theorem r1042 (n : Nat) : run0 table (0*n+64) (z1042.eval n) = some (z1043.eval n) :=
  Packed.run_sound table [.steps 64] h1042 n

theorem h1043 : Packed.run table [.steps 64] z1043 = some ⟨z1044,0,64⟩ := by decide +kernel
theorem r1043 (n : Nat) : run0 table (0*n+64) (z1043.eval n) = some (z1044.eval n) :=
  Packed.run_sound table [.steps 64] h1043 n

theorem h1044 : Packed.run table [.steps 58] z1044 = some ⟨z1045,0,58⟩ := by decide +kernel
theorem r1044 (n : Nat) : run0 table (0*n+58) (z1044.eval n) = some (z1045.eval n) :=
  Packed.run_sound table [.steps 58] h1044 n

theorem h1045 : Packed.run table [.steps 29] z1045 = some ⟨z1046,0,29⟩ := by decide +kernel
theorem r1045 (n : Nat) : run0 table (0*n+29) (z1045.eval n) = some (z1046.eval n) :=
  Packed.run_sound table [.steps 29] h1045 n

theorem h1046 : Packed.run table [.right 1 182] z1046 = some ⟨z1047,182,0⟩ := by decide +kernel
theorem r1046 (n : Nat) : run0 table (182*n+0) (z1046.eval n) = some (z1047.eval n) :=
  Packed.run_sound table [.right 1 182] h1046 n

theorem h1047 : Packed.run table [.steps 23] z1047 = some ⟨z1048,0,23⟩ := by decide +kernel
theorem r1047 (n : Nat) : run0 table (0*n+23) (z1047.eval n) = some (z1048.eval n) :=
  Packed.run_sound table [.steps 23] h1047 n

theorem h1048 : Packed.run table [.right 1 50] z1048 = some ⟨z1049,50,0⟩ := by decide +kernel
theorem r1048 (n : Nat) : run0 table (50*n+0) (z1048.eval n) = some (z1049.eval n) :=
  Packed.run_sound table [.right 1 50] h1048 n

theorem h1049 : Packed.run table [.steps 64] z1049 = some ⟨z1050,0,64⟩ := by decide +kernel
theorem r1049 (n : Nat) : run0 table (0*n+64) (z1049.eval n) = some (z1050.eval n) :=
  Packed.run_sound table [.steps 64] h1049 n

theorem h1050 : Packed.run table [.steps 64] z1050 = some ⟨z1051,0,64⟩ := by decide +kernel
theorem r1050 (n : Nat) : run0 table (0*n+64) (z1050.eval n) = some (z1051.eval n) :=
  Packed.run_sound table [.steps 64] h1050 n

theorem h1051 : Packed.run table [.steps 30] z1051 = some ⟨z1052,0,30⟩ := by decide +kernel
theorem r1051 (n : Nat) : run0 table (0*n+30) (z1051.eval n) = some (z1052.eval n) :=
  Packed.run_sound table [.steps 30] h1051 n

theorem h1052 : Packed.run table [.left 1 90] z1052 = some ⟨z1053,90,0⟩ := by decide +kernel
theorem r1052 (n : Nat) : run0 table (90*n+0) (z1052.eval n) = some (z1053.eval n) :=
  Packed.run_sound table [.left 1 90] h1052 n

theorem h1053 : Packed.run table [.steps 33] z1053 = some ⟨z1054,0,33⟩ := by decide +kernel
theorem r1053 (n : Nat) : run0 table (0*n+33) (z1053.eval n) = some (z1054.eval n) :=
  Packed.run_sound table [.steps 33] h1053 n

theorem h1054 : Packed.run table [.left 0 266] z1054 = some ⟨z1055,266,0⟩ := by decide +kernel
theorem r1054 (n : Nat) : run0 table (266*n+0) (z1054.eval n) = some (z1055.eval n) :=
  Packed.run_sound table [.left 0 266] h1054 n

theorem h1055 : Packed.run table [.steps 64] z1055 = some ⟨z1056,0,64⟩ := by decide +kernel
theorem r1055 (n : Nat) : run0 table (0*n+64) (z1055.eval n) = some (z1056.eval n) :=
  Packed.run_sound table [.steps 64] h1055 n

theorem part1040 (n : Nat) : run0 table (588*n+615) (z1040.eval n) = some (z1056.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1040 n) (r1041 n)) (affineJoin (r1042 n) (r1043 n))) (affineJoin (affineJoin (r1044 n) (r1045 n)) (affineJoin (r1046 n) (r1047 n)))) (affineJoin (affineJoin (affineJoin (r1048 n) (r1049 n)) (affineJoin (r1050 n) (r1051 n))) (affineJoin (affineJoin (r1052 n) (r1053 n)) (affineJoin (r1054 n) (r1055 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

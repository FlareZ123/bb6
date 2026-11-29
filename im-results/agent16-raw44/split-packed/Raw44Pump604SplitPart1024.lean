import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1024 : Packed.run table [.steps 64] z1024 = some ⟨z1025,0,64⟩ := by decide +kernel
theorem r1024 (n : Nat) : run0 table (0*n+64) (z1024.eval n) = some (z1025.eval n) :=
  Packed.run_sound table [.steps 64] h1024 n

theorem h1025 : Packed.run table [.steps 58] z1025 = some ⟨z1026,0,58⟩ := by decide +kernel
theorem r1025 (n : Nat) : run0 table (0*n+58) (z1025.eval n) = some (z1026.eval n) :=
  Packed.run_sound table [.steps 58] h1025 n

theorem h1026 : Packed.run table [.steps 64] z1026 = some ⟨z1027,0,64⟩ := by decide +kernel
theorem r1026 (n : Nat) : run0 table (0*n+64) (z1026.eval n) = some (z1027.eval n) :=
  Packed.run_sound table [.steps 64] h1026 n

theorem h1027 : Packed.run table [.steps 3] z1027 = some ⟨z1028,0,3⟩ := by decide +kernel
theorem r1027 (n : Nat) : run0 table (0*n+3) (z1027.eval n) = some (z1028.eval n) :=
  Packed.run_sound table [.steps 3] h1027 n

theorem h1028 : Packed.run table [.right 1 182] z1028 = some ⟨z1029,182,0⟩ := by decide +kernel
theorem r1028 (n : Nat) : run0 table (182*n+0) (z1028.eval n) = some (z1029.eval n) :=
  Packed.run_sound table [.right 1 182] h1028 n

theorem h1029 : Packed.run table [.steps 23] z1029 = some ⟨z1030,0,23⟩ := by decide +kernel
theorem r1029 (n : Nat) : run0 table (0*n+23) (z1029.eval n) = some (z1030.eval n) :=
  Packed.run_sound table [.steps 23] h1029 n

theorem h1030 : Packed.run table [.right 1 50] z1030 = some ⟨z1031,50,0⟩ := by decide +kernel
theorem r1030 (n : Nat) : run0 table (50*n+0) (z1030.eval n) = some (z1031.eval n) :=
  Packed.run_sound table [.right 1 50] h1030 n

theorem h1031 : Packed.run table [.steps 64] z1031 = some ⟨z1032,0,64⟩ := by decide +kernel
theorem r1031 (n : Nat) : run0 table (0*n+64) (z1031.eval n) = some (z1032.eval n) :=
  Packed.run_sound table [.steps 64] h1031 n

theorem h1032 : Packed.run table [.steps 64] z1032 = some ⟨z1033,0,64⟩ := by decide +kernel
theorem r1032 (n : Nat) : run0 table (0*n+64) (z1032.eval n) = some (z1033.eval n) :=
  Packed.run_sound table [.steps 64] h1032 n

theorem h1033 : Packed.run table [.steps 30] z1033 = some ⟨z1034,0,30⟩ := by decide +kernel
theorem r1033 (n : Nat) : run0 table (0*n+30) (z1033.eval n) = some (z1034.eval n) :=
  Packed.run_sound table [.steps 30] h1033 n

theorem h1034 : Packed.run table [.left 1 90] z1034 = some ⟨z1035,90,0⟩ := by decide +kernel
theorem r1034 (n : Nat) : run0 table (90*n+0) (z1034.eval n) = some (z1035.eval n) :=
  Packed.run_sound table [.left 1 90] h1034 n

theorem h1035 : Packed.run table [.steps 33] z1035 = some ⟨z1036,0,33⟩ := by decide +kernel
theorem r1035 (n : Nat) : run0 table (0*n+33) (z1035.eval n) = some (z1036.eval n) :=
  Packed.run_sound table [.steps 33] h1035 n

theorem h1036 : Packed.run table [.left 0 266] z1036 = some ⟨z1037,266,0⟩ := by decide +kernel
theorem r1036 (n : Nat) : run0 table (266*n+0) (z1036.eval n) = some (z1037.eval n) :=
  Packed.run_sound table [.left 0 266] h1036 n

theorem h1037 : Packed.run table [.steps 64] z1037 = some ⟨z1038,0,64⟩ := by decide +kernel
theorem r1037 (n : Nat) : run0 table (0*n+64) (z1037.eval n) = some (z1038.eval n) :=
  Packed.run_sound table [.steps 64] h1037 n

theorem h1038 : Packed.run table [.steps 64] z1038 = some ⟨z1039,0,64⟩ := by decide +kernel
theorem r1038 (n : Nat) : run0 table (0*n+64) (z1038.eval n) = some (z1039.eval n) :=
  Packed.run_sound table [.steps 64] h1038 n

theorem h1039 : Packed.run table [.steps 64] z1039 = some ⟨z1040,0,64⟩ := by decide +kernel
theorem r1039 (n : Nat) : run0 table (0*n+64) (z1039.eval n) = some (z1040.eval n) :=
  Packed.run_sound table [.steps 64] h1039 n

theorem part1024 (n : Nat) : run0 table (588*n+595) (z1024.eval n) = some (z1040.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1024 n) (r1025 n)) (affineJoin (r1026 n) (r1027 n))) (affineJoin (affineJoin (r1028 n) (r1029 n)) (affineJoin (r1030 n) (r1031 n)))) (affineJoin (affineJoin (affineJoin (r1032 n) (r1033 n)) (affineJoin (r1034 n) (r1035 n))) (affineJoin (affineJoin (r1036 n) (r1037 n)) (affineJoin (r1038 n) (r1039 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

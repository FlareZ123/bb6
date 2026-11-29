import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1056 : Packed.run table [.steps 64] z1056 = some ⟨z1057,0,64⟩ := by decide +kernel
theorem r1056 (n : Nat) : run0 table (0*n+64) (z1056.eval n) = some (z1057.eval n) :=
  Packed.run_sound table [.steps 64] h1056 n

theorem h1057 : Packed.run table [.steps 64] z1057 = some ⟨z1058,0,64⟩ := by decide +kernel
theorem r1057 (n : Nat) : run0 table (0*n+64) (z1057.eval n) = some (z1058.eval n) :=
  Packed.run_sound table [.steps 64] h1057 n

theorem h1058 : Packed.run table [.steps 58] z1058 = some ⟨z1059,0,58⟩ := by decide +kernel
theorem r1058 (n : Nat) : run0 table (0*n+58) (z1058.eval n) = some (z1059.eval n) :=
  Packed.run_sound table [.steps 58] h1058 n

theorem h1059 : Packed.run table [.steps 64] z1059 = some ⟨z1060,0,64⟩ := by decide +kernel
theorem r1059 (n : Nat) : run0 table (0*n+64) (z1059.eval n) = some (z1060.eval n) :=
  Packed.run_sound table [.steps 64] h1059 n

theorem h1060 : Packed.run table [.steps 64] z1060 = some ⟨z1061,0,64⟩ := by decide +kernel
theorem r1060 (n : Nat) : run0 table (0*n+64) (z1060.eval n) = some (z1061.eval n) :=
  Packed.run_sound table [.steps 64] h1060 n

theorem h1061 : Packed.run table [.steps 64] z1061 = some ⟨z1062,0,64⟩ := by decide +kernel
theorem r1061 (n : Nat) : run0 table (0*n+64) (z1061.eval n) = some (z1062.eval n) :=
  Packed.run_sound table [.steps 64] h1061 n

theorem h1062 : Packed.run table [.steps 58] z1062 = some ⟨z1063,0,58⟩ := by decide +kernel
theorem r1062 (n : Nat) : run0 table (0*n+58) (z1062.eval n) = some (z1063.eval n) :=
  Packed.run_sound table [.steps 58] h1062 n

theorem h1063 : Packed.run table [.steps 43] z1063 = some ⟨z1064,0,43⟩ := by decide +kernel
theorem r1063 (n : Nat) : run0 table (0*n+43) (z1063.eval n) = some (z1064.eval n) :=
  Packed.run_sound table [.steps 43] h1063 n

theorem h1064 : Packed.run table [.right 1 182] z1064 = some ⟨z1065,182,0⟩ := by decide +kernel
theorem r1064 (n : Nat) : run0 table (182*n+0) (z1064.eval n) = some (z1065.eval n) :=
  Packed.run_sound table [.right 1 182] h1064 n

theorem h1065 : Packed.run table [.steps 23] z1065 = some ⟨z1066,0,23⟩ := by decide +kernel
theorem r1065 (n : Nat) : run0 table (0*n+23) (z1065.eval n) = some (z1066.eval n) :=
  Packed.run_sound table [.steps 23] h1065 n

theorem h1066 : Packed.run table [.right 1 50] z1066 = some ⟨z1067,50,0⟩ := by decide +kernel
theorem r1066 (n : Nat) : run0 table (50*n+0) (z1066.eval n) = some (z1067.eval n) :=
  Packed.run_sound table [.right 1 50] h1066 n

theorem h1067 : Packed.run table [.steps 64] z1067 = some ⟨z1068,0,64⟩ := by decide +kernel
theorem r1067 (n : Nat) : run0 table (0*n+64) (z1067.eval n) = some (z1068.eval n) :=
  Packed.run_sound table [.steps 64] h1067 n

theorem h1068 : Packed.run table [.steps 64] z1068 = some ⟨z1069,0,64⟩ := by decide +kernel
theorem r1068 (n : Nat) : run0 table (0*n+64) (z1068.eval n) = some (z1069.eval n) :=
  Packed.run_sound table [.steps 64] h1068 n

theorem h1069 : Packed.run table [.steps 30] z1069 = some ⟨z1070,0,30⟩ := by decide +kernel
theorem r1069 (n : Nat) : run0 table (0*n+30) (z1069.eval n) = some (z1070.eval n) :=
  Packed.run_sound table [.steps 30] h1069 n

theorem h1070 : Packed.run table [.left 1 90] z1070 = some ⟨z1071,90,0⟩ := by decide +kernel
theorem r1070 (n : Nat) : run0 table (90*n+0) (z1070.eval n) = some (z1071.eval n) :=
  Packed.run_sound table [.left 1 90] h1070 n

theorem h1071 : Packed.run table [.steps 33] z1071 = some ⟨z1072,0,33⟩ := by decide +kernel
theorem r1071 (n : Nat) : run0 table (0*n+33) (z1071.eval n) = some (z1072.eval n) :=
  Packed.run_sound table [.steps 33] h1071 n

theorem part1056 (n : Nat) : run0 table (322*n+693) (z1056.eval n) = some (z1072.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1056 n) (r1057 n)) (affineJoin (r1058 n) (r1059 n))) (affineJoin (affineJoin (r1060 n) (r1061 n)) (affineJoin (r1062 n) (r1063 n)))) (affineJoin (affineJoin (affineJoin (r1064 n) (r1065 n)) (affineJoin (r1066 n) (r1067 n))) (affineJoin (affineJoin (r1068 n) (r1069 n)) (affineJoin (r1070 n) (r1071 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

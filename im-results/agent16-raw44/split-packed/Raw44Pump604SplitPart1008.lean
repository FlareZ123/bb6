import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h1008 : Packed.run table [.steps 33] z1008 = some ⟨z1009,0,33⟩ := by decide +kernel
theorem r1008 (n : Nat) : run0 table (0*n+33) (z1008.eval n) = some (z1009.eval n) :=
  Packed.run_sound table [.steps 33] h1008 n

theorem h1009 : Packed.run table [.left 0 266] z1009 = some ⟨z1010,266,0⟩ := by decide +kernel
theorem r1009 (n : Nat) : run0 table (266*n+0) (z1009.eval n) = some (z1010.eval n) :=
  Packed.run_sound table [.left 0 266] h1009 n

theorem h1010 : Packed.run table [.steps 64] z1010 = some ⟨z1011,0,64⟩ := by decide +kernel
theorem r1010 (n : Nat) : run0 table (0*n+64) (z1010.eval n) = some (z1011.eval n) :=
  Packed.run_sound table [.steps 64] h1010 n

theorem h1011 : Packed.run table [.steps 64] z1011 = some ⟨z1012,0,64⟩ := by decide +kernel
theorem r1011 (n : Nat) : run0 table (0*n+64) (z1011.eval n) = some (z1012.eval n) :=
  Packed.run_sound table [.steps 64] h1011 n

theorem h1012 : Packed.run table [.steps 64] z1012 = some ⟨z1013,0,64⟩ := by decide +kernel
theorem r1012 (n : Nat) : run0 table (0*n+64) (z1012.eval n) = some (z1013.eval n) :=
  Packed.run_sound table [.steps 64] h1012 n

theorem h1013 : Packed.run table [.steps 58] z1013 = some ⟨z1014,0,58⟩ := by decide +kernel
theorem r1013 (n : Nat) : run0 table (0*n+58) (z1013.eval n) = some (z1014.eval n) :=
  Packed.run_sound table [.steps 58] h1013 n

theorem h1014 : Packed.run table [.steps 64] z1014 = some ⟨z1015,0,64⟩ := by decide +kernel
theorem r1014 (n : Nat) : run0 table (0*n+64) (z1014.eval n) = some (z1015.eval n) :=
  Packed.run_sound table [.steps 64] h1014 n

theorem h1015 : Packed.run table [.steps 64] z1015 = some ⟨z1016,0,64⟩ := by decide +kernel
theorem r1015 (n : Nat) : run0 table (0*n+64) (z1015.eval n) = some (z1016.eval n) :=
  Packed.run_sound table [.steps 64] h1015 n

theorem h1016 : Packed.run table [.steps 64] z1016 = some ⟨z1017,0,64⟩ := by decide +kernel
theorem r1016 (n : Nat) : run0 table (0*n+64) (z1016.eval n) = some (z1017.eval n) :=
  Packed.run_sound table [.steps 64] h1016 n

theorem h1017 : Packed.run table [.steps 58] z1017 = some ⟨z1018,0,58⟩ := by decide +kernel
theorem r1017 (n : Nat) : run0 table (0*n+58) (z1017.eval n) = some (z1018.eval n) :=
  Packed.run_sound table [.steps 58] h1017 n

theorem h1018 : Packed.run table [.steps 64] z1018 = some ⟨z1019,0,64⟩ := by decide +kernel
theorem r1018 (n : Nat) : run0 table (0*n+64) (z1018.eval n) = some (z1019.eval n) :=
  Packed.run_sound table [.steps 64] h1018 n

theorem h1019 : Packed.run table [.steps 64] z1019 = some ⟨z1020,0,64⟩ := by decide +kernel
theorem r1019 (n : Nat) : run0 table (0*n+64) (z1019.eval n) = some (z1020.eval n) :=
  Packed.run_sound table [.steps 64] h1019 n

theorem h1020 : Packed.run table [.steps 64] z1020 = some ⟨z1021,0,64⟩ := by decide +kernel
theorem r1020 (n : Nat) : run0 table (0*n+64) (z1020.eval n) = some (z1021.eval n) :=
  Packed.run_sound table [.steps 64] h1020 n

theorem h1021 : Packed.run table [.steps 58] z1021 = some ⟨z1022,0,58⟩ := by decide +kernel
theorem r1021 (n : Nat) : run0 table (0*n+58) (z1021.eval n) = some (z1022.eval n) :=
  Packed.run_sound table [.steps 58] h1021 n

theorem h1022 : Packed.run table [.steps 64] z1022 = some ⟨z1023,0,64⟩ := by decide +kernel
theorem r1022 (n : Nat) : run0 table (0*n+64) (z1022.eval n) = some (z1023.eval n) :=
  Packed.run_sound table [.steps 64] h1022 n

theorem h1023 : Packed.run table [.steps 64] z1023 = some ⟨z1024,0,64⟩ := by decide +kernel
theorem r1023 (n : Nat) : run0 table (0*n+64) (z1023.eval n) = some (z1024.eval n) :=
  Packed.run_sound table [.steps 64] h1023 n

theorem part1008 (n : Nat) : run0 table (266*n+911) (z1008.eval n) = some (z1024.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r1008 n) (r1009 n)) (affineJoin (r1010 n) (r1011 n))) (affineJoin (affineJoin (r1012 n) (r1013 n)) (affineJoin (r1014 n) (r1015 n)))) (affineJoin (affineJoin (affineJoin (r1016 n) (r1017 n)) (affineJoin (r1018 n) (r1019 n))) (affineJoin (affineJoin (r1020 n) (r1021 n)) (affineJoin (r1022 n) (r1023 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

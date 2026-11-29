import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h896 : Packed.run table [.steps 64] z896 = some ⟨z897,0,64⟩ := by decide +kernel
theorem r896 (n : Nat) : run0 table (0*n+64) (z896.eval n) = some (z897.eval n) :=
  Packed.run_sound table [.steps 64] h896 n

theorem h897 : Packed.run table [.steps 64] z897 = some ⟨z898,0,64⟩ := by decide +kernel
theorem r897 (n : Nat) : run0 table (0*n+64) (z897.eval n) = some (z898.eval n) :=
  Packed.run_sound table [.steps 64] h897 n

theorem h898 : Packed.run table [.steps 64] z898 = some ⟨z899,0,64⟩ := by decide +kernel
theorem r898 (n : Nat) : run0 table (0*n+64) (z898.eval n) = some (z899.eval n) :=
  Packed.run_sound table [.steps 64] h898 n

theorem h899 : Packed.run table [.steps 58] z899 = some ⟨z900,0,58⟩ := by decide +kernel
theorem r899 (n : Nat) : run0 table (0*n+58) (z899.eval n) = some (z900.eval n) :=
  Packed.run_sound table [.steps 58] h899 n

theorem h900 : Packed.run table [.steps 36] z900 = some ⟨z901,0,36⟩ := by decide +kernel
theorem r900 (n : Nat) : run0 table (0*n+36) (z900.eval n) = some (z901.eval n) :=
  Packed.run_sound table [.steps 36] h900 n

theorem h901 : Packed.run table [.left 0 405] z901 = some ⟨z902,405,0⟩ := by decide +kernel
theorem r901 (n : Nat) : run0 table (405*n+0) (z901.eval n) = some (z902.eval n) :=
  Packed.run_sound table [.left 0 405] h901 n

theorem h902 : Packed.run table [.steps 64] z902 = some ⟨z903,0,64⟩ := by decide +kernel
theorem r902 (n : Nat) : run0 table (0*n+64) (z902.eval n) = some (z903.eval n) :=
  Packed.run_sound table [.steps 64] h902 n

theorem h903 : Packed.run table [.steps 55] z903 = some ⟨z904,0,55⟩ := by decide +kernel
theorem r903 (n : Nat) : run0 table (0*n+55) (z903.eval n) = some (z904.eval n) :=
  Packed.run_sound table [.steps 55] h903 n

theorem part896 (n : Nat) : run0 table (405*n+405) (z896.eval n) = some (z904.eval n) :=
  (affineJoin (affineJoin (affineJoin (r896 n) (r897 n)) (affineJoin (r898 n) (r899 n))) (affineJoin (affineJoin (r900 n) (r901 n)) (affineJoin (r902 n) (r903 n))))

end BB6Coverage.Agent16.Raw44Pump302Split

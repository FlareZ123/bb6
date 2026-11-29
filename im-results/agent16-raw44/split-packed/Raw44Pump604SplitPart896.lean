import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h896 : Packed.run table [.steps 23] z896 = some ⟨z897,0,23⟩ := by decide +kernel
theorem r896 (n : Nat) : run0 table (0*n+23) (z896.eval n) = some (z897.eval n) :=
  Packed.run_sound table [.steps 23] h896 n

theorem h897 : Packed.run table [.right 1 182] z897 = some ⟨z898,182,0⟩ := by decide +kernel
theorem r897 (n : Nat) : run0 table (182*n+0) (z897.eval n) = some (z898.eval n) :=
  Packed.run_sound table [.right 1 182] h897 n

theorem h898 : Packed.run table [.steps 23] z898 = some ⟨z899,0,23⟩ := by decide +kernel
theorem r898 (n : Nat) : run0 table (0*n+23) (z898.eval n) = some (z899.eval n) :=
  Packed.run_sound table [.steps 23] h898 n

theorem h899 : Packed.run table [.right 1 50] z899 = some ⟨z900,50,0⟩ := by decide +kernel
theorem r899 (n : Nat) : run0 table (50*n+0) (z899.eval n) = some (z900.eval n) :=
  Packed.run_sound table [.right 1 50] h899 n

theorem h900 : Packed.run table [.steps 64] z900 = some ⟨z901,0,64⟩ := by decide +kernel
theorem r900 (n : Nat) : run0 table (0*n+64) (z900.eval n) = some (z901.eval n) :=
  Packed.run_sound table [.steps 64] h900 n

theorem h901 : Packed.run table [.steps 64] z901 = some ⟨z902,0,64⟩ := by decide +kernel
theorem r901 (n : Nat) : run0 table (0*n+64) (z901.eval n) = some (z902.eval n) :=
  Packed.run_sound table [.steps 64] h901 n

theorem h902 : Packed.run table [.steps 16] z902 = some ⟨z903,0,16⟩ := by decide +kernel
theorem r902 (n : Nat) : run0 table (0*n+16) (z902.eval n) = some (z903.eval n) :=
  Packed.run_sound table [.steps 16] h902 n

theorem h903 : Packed.run table [.left 1 90] z903 = some ⟨z904,90,0⟩ := by decide +kernel
theorem r903 (n : Nat) : run0 table (90*n+0) (z903.eval n) = some (z904.eval n) :=
  Packed.run_sound table [.left 1 90] h903 n

theorem h904 : Packed.run table [.steps 33] z904 = some ⟨z905,0,33⟩ := by decide +kernel
theorem r904 (n : Nat) : run0 table (0*n+33) (z904.eval n) = some (z905.eval n) :=
  Packed.run_sound table [.steps 33] h904 n

theorem h905 : Packed.run table [.left 0 266] z905 = some ⟨z906,266,0⟩ := by decide +kernel
theorem r905 (n : Nat) : run0 table (266*n+0) (z905.eval n) = some (z906.eval n) :=
  Packed.run_sound table [.left 0 266] h905 n

theorem h906 : Packed.run table [.steps 64] z906 = some ⟨z907,0,64⟩ := by decide +kernel
theorem r906 (n : Nat) : run0 table (0*n+64) (z906.eval n) = some (z907.eval n) :=
  Packed.run_sound table [.steps 64] h906 n

theorem h907 : Packed.run table [.steps 64] z907 = some ⟨z908,0,64⟩ := by decide +kernel
theorem r907 (n : Nat) : run0 table (0*n+64) (z907.eval n) = some (z908.eval n) :=
  Packed.run_sound table [.steps 64] h907 n

theorem h908 : Packed.run table [.steps 64] z908 = some ⟨z909,0,64⟩ := by decide +kernel
theorem r908 (n : Nat) : run0 table (0*n+64) (z908.eval n) = some (z909.eval n) :=
  Packed.run_sound table [.steps 64] h908 n

theorem h909 : Packed.run table [.steps 58] z909 = some ⟨z910,0,58⟩ := by decide +kernel
theorem r909 (n : Nat) : run0 table (0*n+58) (z909.eval n) = some (z910.eval n) :=
  Packed.run_sound table [.steps 58] h909 n

theorem h910 : Packed.run table [.steps 64] z910 = some ⟨z911,0,64⟩ := by decide +kernel
theorem r910 (n : Nat) : run0 table (0*n+64) (z910.eval n) = some (z911.eval n) :=
  Packed.run_sound table [.steps 64] h910 n

theorem h911 : Packed.run table [.steps 64] z911 = some ⟨z912,0,64⟩ := by decide +kernel
theorem r911 (n : Nat) : run0 table (0*n+64) (z911.eval n) = some (z912.eval n) :=
  Packed.run_sound table [.steps 64] h911 n

theorem part896 (n : Nat) : run0 table (588*n+601) (z896.eval n) = some (z912.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r896 n) (r897 n)) (affineJoin (r898 n) (r899 n))) (affineJoin (affineJoin (r900 n) (r901 n)) (affineJoin (r902 n) (r903 n)))) (affineJoin (affineJoin (affineJoin (r904 n) (r905 n)) (affineJoin (r906 n) (r907 n))) (affineJoin (affineJoin (r908 n) (r909 n)) (affineJoin (r910 n) (r911 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

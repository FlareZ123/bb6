import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h800 : Packed.run table [.steps 23] z800 = some ⟨z801,0,23⟩ := by decide +kernel
theorem r800 (n : Nat) : run0 table (0*n+23) (z800.eval n) = some (z801.eval n) :=
  Packed.run_sound table [.steps 23] h800 n

theorem h801 : Packed.run table [.right 1 182] z801 = some ⟨z802,182,0⟩ := by decide +kernel
theorem r801 (n : Nat) : run0 table (182*n+0) (z801.eval n) = some (z802.eval n) :=
  Packed.run_sound table [.right 1 182] h801 n

theorem h802 : Packed.run table [.steps 23] z802 = some ⟨z803,0,23⟩ := by decide +kernel
theorem r802 (n : Nat) : run0 table (0*n+23) (z802.eval n) = some (z803.eval n) :=
  Packed.run_sound table [.steps 23] h802 n

theorem h803 : Packed.run table [.right 1 50] z803 = some ⟨z804,50,0⟩ := by decide +kernel
theorem r803 (n : Nat) : run0 table (50*n+0) (z803.eval n) = some (z804.eval n) :=
  Packed.run_sound table [.right 1 50] h803 n

theorem h804 : Packed.run table [.steps 64] z804 = some ⟨z805,0,64⟩ := by decide +kernel
theorem r804 (n : Nat) : run0 table (0*n+64) (z804.eval n) = some (z805.eval n) :=
  Packed.run_sound table [.steps 64] h804 n

theorem h805 : Packed.run table [.steps 64] z805 = some ⟨z806,0,64⟩ := by decide +kernel
theorem r805 (n : Nat) : run0 table (0*n+64) (z805.eval n) = some (z806.eval n) :=
  Packed.run_sound table [.steps 64] h805 n

theorem h806 : Packed.run table [.steps 2] z806 = some ⟨z807,0,2⟩ := by decide +kernel
theorem r806 (n : Nat) : run0 table (0*n+2) (z806.eval n) = some (z807.eval n) :=
  Packed.run_sound table [.steps 2] h806 n

theorem h807 : Packed.run table [.left 1 90] z807 = some ⟨z808,90,0⟩ := by decide +kernel
theorem r807 (n : Nat) : run0 table (90*n+0) (z807.eval n) = some (z808.eval n) :=
  Packed.run_sound table [.left 1 90] h807 n

theorem h808 : Packed.run table [.steps 33] z808 = some ⟨z809,0,33⟩ := by decide +kernel
theorem r808 (n : Nat) : run0 table (0*n+33) (z808.eval n) = some (z809.eval n) :=
  Packed.run_sound table [.steps 33] h808 n

theorem h809 : Packed.run table [.left 0 266] z809 = some ⟨z810,266,0⟩ := by decide +kernel
theorem r809 (n : Nat) : run0 table (266*n+0) (z809.eval n) = some (z810.eval n) :=
  Packed.run_sound table [.left 0 266] h809 n

theorem h810 : Packed.run table [.steps 64] z810 = some ⟨z811,0,64⟩ := by decide +kernel
theorem r810 (n : Nat) : run0 table (0*n+64) (z810.eval n) = some (z811.eval n) :=
  Packed.run_sound table [.steps 64] h810 n

theorem h811 : Packed.run table [.steps 64] z811 = some ⟨z812,0,64⟩ := by decide +kernel
theorem r811 (n : Nat) : run0 table (0*n+64) (z811.eval n) = some (z812.eval n) :=
  Packed.run_sound table [.steps 64] h811 n

theorem h812 : Packed.run table [.steps 64] z812 = some ⟨z813,0,64⟩ := by decide +kernel
theorem r812 (n : Nat) : run0 table (0*n+64) (z812.eval n) = some (z813.eval n) :=
  Packed.run_sound table [.steps 64] h812 n

theorem h813 : Packed.run table [.steps 58] z813 = some ⟨z814,0,58⟩ := by decide +kernel
theorem r813 (n : Nat) : run0 table (0*n+58) (z813.eval n) = some (z814.eval n) :=
  Packed.run_sound table [.steps 58] h813 n

theorem h814 : Packed.run table [.steps 64] z814 = some ⟨z815,0,64⟩ := by decide +kernel
theorem r814 (n : Nat) : run0 table (0*n+64) (z814.eval n) = some (z815.eval n) :=
  Packed.run_sound table [.steps 64] h814 n

theorem h815 : Packed.run table [.steps 64] z815 = some ⟨z816,0,64⟩ := by decide +kernel
theorem r815 (n : Nat) : run0 table (0*n+64) (z815.eval n) = some (z816.eval n) :=
  Packed.run_sound table [.steps 64] h815 n

theorem part800 (n : Nat) : run0 table (588*n+587) (z800.eval n) = some (z816.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r800 n) (r801 n)) (affineJoin (r802 n) (r803 n))) (affineJoin (affineJoin (r804 n) (r805 n)) (affineJoin (r806 n) (r807 n)))) (affineJoin (affineJoin (affineJoin (r808 n) (r809 n)) (affineJoin (r810 n) (r811 n))) (affineJoin (affineJoin (r812 n) (r813 n)) (affineJoin (r814 n) (r815 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

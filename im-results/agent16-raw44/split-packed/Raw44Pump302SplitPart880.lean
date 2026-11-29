import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h880 : Packed.run table [.steps 64] z880 = some ⟨z881,0,64⟩ := by decide +kernel
theorem r880 (n : Nat) : run0 table (0*n+64) (z880.eval n) = some (z881.eval n) :=
  Packed.run_sound table [.steps 64] h880 n

theorem h881 : Packed.run table [.steps 64] z881 = some ⟨z882,0,64⟩ := by decide +kernel
theorem r881 (n : Nat) : run0 table (0*n+64) (z881.eval n) = some (z882.eval n) :=
  Packed.run_sound table [.steps 64] h881 n

theorem h882 : Packed.run table [.steps 51] z882 = some ⟨z883,0,51⟩ := by decide +kernel
theorem r882 (n : Nat) : run0 table (0*n+51) (z882.eval n) = some (z883.eval n) :=
  Packed.run_sound table [.steps 51] h882 n

theorem h883 : Packed.run table [.left 0 405] z883 = some ⟨z884,405,0⟩ := by decide +kernel
theorem r883 (n : Nat) : run0 table (405*n+0) (z883.eval n) = some (z884.eval n) :=
  Packed.run_sound table [.left 0 405] h883 n

theorem h884 : Packed.run table [.steps 64] z884 = some ⟨z885,0,64⟩ := by decide +kernel
theorem r884 (n : Nat) : run0 table (0*n+64) (z884.eval n) = some (z885.eval n) :=
  Packed.run_sound table [.steps 64] h884 n

theorem h885 : Packed.run table [.steps 64] z885 = some ⟨z886,0,64⟩ := by decide +kernel
theorem r885 (n : Nat) : run0 table (0*n+64) (z885.eval n) = some (z886.eval n) :=
  Packed.run_sound table [.steps 64] h885 n

theorem h886 : Packed.run table [.steps 37] z886 = some ⟨z887,0,37⟩ := by decide +kernel
theorem r886 (n : Nat) : run0 table (0*n+37) (z886.eval n) = some (z887.eval n) :=
  Packed.run_sound table [.steps 37] h886 n

theorem h887 : Packed.run table [.right 1 255] z887 = some ⟨z888,255,0⟩ := by decide +kernel
theorem r887 (n : Nat) : run0 table (255*n+0) (z887.eval n) = some (z888.eval n) :=
  Packed.run_sound table [.right 1 255] h887 n

theorem h888 : Packed.run table [.steps 64] z888 = some ⟨z889,0,64⟩ := by decide +kernel
theorem r888 (n : Nat) : run0 table (0*n+64) (z888.eval n) = some (z889.eval n) :=
  Packed.run_sound table [.steps 64] h888 n

theorem h889 : Packed.run table [.steps 64] z889 = some ⟨z890,0,64⟩ := by decide +kernel
theorem r889 (n : Nat) : run0 table (0*n+64) (z889.eval n) = some (z890.eval n) :=
  Packed.run_sound table [.steps 64] h889 n

theorem h890 : Packed.run table [.steps 64] z890 = some ⟨z891,0,64⟩ := by decide +kernel
theorem r890 (n : Nat) : run0 table (0*n+64) (z890.eval n) = some (z891.eval n) :=
  Packed.run_sound table [.steps 64] h890 n

theorem h891 : Packed.run table [.steps 58] z891 = some ⟨z892,0,58⟩ := by decide +kernel
theorem r891 (n : Nat) : run0 table (0*n+58) (z891.eval n) = some (z892.eval n) :=
  Packed.run_sound table [.steps 58] h891 n

theorem h892 : Packed.run table [.steps 64] z892 = some ⟨z893,0,64⟩ := by decide +kernel
theorem r892 (n : Nat) : run0 table (0*n+64) (z892.eval n) = some (z893.eval n) :=
  Packed.run_sound table [.steps 64] h892 n

theorem h893 : Packed.run table [.steps 64] z893 = some ⟨z894,0,64⟩ := by decide +kernel
theorem r893 (n : Nat) : run0 table (0*n+64) (z893.eval n) = some (z894.eval n) :=
  Packed.run_sound table [.steps 64] h893 n

theorem h894 : Packed.run table [.steps 64] z894 = some ⟨z895,0,64⟩ := by decide +kernel
theorem r894 (n : Nat) : run0 table (0*n+64) (z894.eval n) = some (z895.eval n) :=
  Packed.run_sound table [.steps 64] h894 n

theorem h895 : Packed.run table [.steps 58] z895 = some ⟨z896,0,58⟩ := by decide +kernel
theorem r895 (n : Nat) : run0 table (0*n+58) (z895.eval n) = some (z896.eval n) :=
  Packed.run_sound table [.steps 58] h895 n

theorem part880 (n : Nat) : run0 table (660*n+844) (z880.eval n) = some (z896.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r880 n) (r881 n)) (affineJoin (r882 n) (r883 n))) (affineJoin (affineJoin (r884 n) (r885 n)) (affineJoin (r886 n) (r887 n)))) (affineJoin (affineJoin (affineJoin (r888 n) (r889 n)) (affineJoin (r890 n) (r891 n))) (affineJoin (affineJoin (r892 n) (r893 n)) (affineJoin (r894 n) (r895 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

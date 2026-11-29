import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h832 : Packed.run table [.steps 30] z832 = some ⟨z833,0,30⟩ := by decide +kernel
theorem r832 (n : Nat) : run0 table (0*n+30) (z832.eval n) = some (z833.eval n) :=
  Packed.run_sound table [.steps 30] h832 n

theorem h833 : Packed.run table [.left 0 405] z833 = some ⟨z834,405,0⟩ := by decide +kernel
theorem r833 (n : Nat) : run0 table (405*n+0) (z833.eval n) = some (z834.eval n) :=
  Packed.run_sound table [.left 0 405] h833 n

theorem h834 : Packed.run table [.steps 64] z834 = some ⟨z835,0,64⟩ := by decide +kernel
theorem r834 (n : Nat) : run0 table (0*n+64) (z834.eval n) = some (z835.eval n) :=
  Packed.run_sound table [.steps 64] h834 n

theorem h835 : Packed.run table [.steps 64] z835 = some ⟨z836,0,64⟩ := by decide +kernel
theorem r835 (n : Nat) : run0 table (0*n+64) (z835.eval n) = some (z836.eval n) :=
  Packed.run_sound table [.steps 64] h835 n

theorem h836 : Packed.run table [.steps 35] z836 = some ⟨z837,0,35⟩ := by decide +kernel
theorem r836 (n : Nat) : run0 table (0*n+35) (z836.eval n) = some (z837.eval n) :=
  Packed.run_sound table [.steps 35] h836 n

theorem h837 : Packed.run table [.right 2 255] z837 = some ⟨z838,255,0⟩ := by decide +kernel
theorem r837 (n : Nat) : run0 table (255*n+0) (z837.eval n) = some (z838.eval n) :=
  Packed.run_sound table [.right 2 255] h837 n

theorem h838 : Packed.run table [.steps 64] z838 = some ⟨z839,0,64⟩ := by decide +kernel
theorem r838 (n : Nat) : run0 table (0*n+64) (z838.eval n) = some (z839.eval n) :=
  Packed.run_sound table [.steps 64] h838 n

theorem h839 : Packed.run table [.steps 64] z839 = some ⟨z840,0,64⟩ := by decide +kernel
theorem r839 (n : Nat) : run0 table (0*n+64) (z839.eval n) = some (z840.eval n) :=
  Packed.run_sound table [.steps 64] h839 n

theorem h840 : Packed.run table [.steps 64] z840 = some ⟨z841,0,64⟩ := by decide +kernel
theorem r840 (n : Nat) : run0 table (0*n+64) (z840.eval n) = some (z841.eval n) :=
  Packed.run_sound table [.steps 64] h840 n

theorem h841 : Packed.run table [.steps 58] z841 = some ⟨z842,0,58⟩ := by decide +kernel
theorem r841 (n : Nat) : run0 table (0*n+58) (z841.eval n) = some (z842.eval n) :=
  Packed.run_sound table [.steps 58] h841 n

theorem h842 : Packed.run table [.steps 64] z842 = some ⟨z843,0,64⟩ := by decide +kernel
theorem r842 (n : Nat) : run0 table (0*n+64) (z842.eval n) = some (z843.eval n) :=
  Packed.run_sound table [.steps 64] h842 n

theorem h843 : Packed.run table [.steps 64] z843 = some ⟨z844,0,64⟩ := by decide +kernel
theorem r843 (n : Nat) : run0 table (0*n+64) (z843.eval n) = some (z844.eval n) :=
  Packed.run_sound table [.steps 64] h843 n

theorem h844 : Packed.run table [.steps 64] z844 = some ⟨z845,0,64⟩ := by decide +kernel
theorem r844 (n : Nat) : run0 table (0*n+64) (z844.eval n) = some (z845.eval n) :=
  Packed.run_sound table [.steps 64] h844 n

theorem h845 : Packed.run table [.steps 58] z845 = some ⟨z846,0,58⟩ := by decide +kernel
theorem r845 (n : Nat) : run0 table (0*n+58) (z845.eval n) = some (z846.eval n) :=
  Packed.run_sound table [.steps 58] h845 n

theorem h846 : Packed.run table [.steps 64] z846 = some ⟨z847,0,64⟩ := by decide +kernel
theorem r846 (n : Nat) : run0 table (0*n+64) (z846.eval n) = some (z847.eval n) :=
  Packed.run_sound table [.steps 64] h846 n

theorem h847 : Packed.run table [.steps 64] z847 = some ⟨z848,0,64⟩ := by decide +kernel
theorem r847 (n : Nat) : run0 table (0*n+64) (z847.eval n) = some (z848.eval n) :=
  Packed.run_sound table [.steps 64] h847 n

theorem part832 (n : Nat) : run0 table (660*n+821) (z832.eval n) = some (z848.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r832 n) (r833 n)) (affineJoin (r834 n) (r835 n))) (affineJoin (affineJoin (r836 n) (r837 n)) (affineJoin (r838 n) (r839 n)))) (affineJoin (affineJoin (affineJoin (r840 n) (r841 n)) (affineJoin (r842 n) (r843 n))) (affineJoin (affineJoin (r844 n) (r845 n)) (affineJoin (r846 n) (r847 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

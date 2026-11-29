import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h832 : Packed.run table [.steps 6] z832 = some ⟨z833,0,6⟩ := by decide +kernel
theorem r832 (n : Nat) : run0 table (0*n+6) (z832.eval n) = some (z833.eval n) :=
  Packed.run_sound table [.steps 6] h832 n

theorem h833 : Packed.run table [.left 1 90] z833 = some ⟨z834,90,0⟩ := by decide +kernel
theorem r833 (n : Nat) : run0 table (90*n+0) (z833.eval n) = some (z834.eval n) :=
  Packed.run_sound table [.left 1 90] h833 n

theorem h834 : Packed.run table [.steps 33] z834 = some ⟨z835,0,33⟩ := by decide +kernel
theorem r834 (n : Nat) : run0 table (0*n+33) (z834.eval n) = some (z835.eval n) :=
  Packed.run_sound table [.steps 33] h834 n

theorem h835 : Packed.run table [.left 0 266] z835 = some ⟨z836,266,0⟩ := by decide +kernel
theorem r835 (n : Nat) : run0 table (266*n+0) (z835.eval n) = some (z836.eval n) :=
  Packed.run_sound table [.left 0 266] h835 n

theorem h836 : Packed.run table [.steps 64] z836 = some ⟨z837,0,64⟩ := by decide +kernel
theorem r836 (n : Nat) : run0 table (0*n+64) (z836.eval n) = some (z837.eval n) :=
  Packed.run_sound table [.steps 64] h836 n

theorem h837 : Packed.run table [.steps 64] z837 = some ⟨z838,0,64⟩ := by decide +kernel
theorem r837 (n : Nat) : run0 table (0*n+64) (z837.eval n) = some (z838.eval n) :=
  Packed.run_sound table [.steps 64] h837 n

theorem h838 : Packed.run table [.steps 64] z838 = some ⟨z839,0,64⟩ := by decide +kernel
theorem r838 (n : Nat) : run0 table (0*n+64) (z838.eval n) = some (z839.eval n) :=
  Packed.run_sound table [.steps 64] h838 n

theorem h839 : Packed.run table [.steps 58] z839 = some ⟨z840,0,58⟩ := by decide +kernel
theorem r839 (n : Nat) : run0 table (0*n+58) (z839.eval n) = some (z840.eval n) :=
  Packed.run_sound table [.steps 58] h839 n

theorem h840 : Packed.run table [.steps 64] z840 = some ⟨z841,0,64⟩ := by decide +kernel
theorem r840 (n : Nat) : run0 table (0*n+64) (z840.eval n) = some (z841.eval n) :=
  Packed.run_sound table [.steps 64] h840 n

theorem h841 : Packed.run table [.steps 64] z841 = some ⟨z842,0,64⟩ := by decide +kernel
theorem r841 (n : Nat) : run0 table (0*n+64) (z841.eval n) = some (z842.eval n) :=
  Packed.run_sound table [.steps 64] h841 n

theorem h842 : Packed.run table [.steps 64] z842 = some ⟨z843,0,64⟩ := by decide +kernel
theorem r842 (n : Nat) : run0 table (0*n+64) (z842.eval n) = some (z843.eval n) :=
  Packed.run_sound table [.steps 64] h842 n

theorem h843 : Packed.run table [.steps 23] z843 = some ⟨z844,0,23⟩ := by decide +kernel
theorem r843 (n : Nat) : run0 table (0*n+23) (z843.eval n) = some (z844.eval n) :=
  Packed.run_sound table [.steps 23] h843 n

theorem h844 : Packed.run table [.right 1 182] z844 = some ⟨z845,182,0⟩ := by decide +kernel
theorem r844 (n : Nat) : run0 table (182*n+0) (z844.eval n) = some (z845.eval n) :=
  Packed.run_sound table [.right 1 182] h844 n

theorem h845 : Packed.run table [.steps 23] z845 = some ⟨z846,0,23⟩ := by decide +kernel
theorem r845 (n : Nat) : run0 table (0*n+23) (z845.eval n) = some (z846.eval n) :=
  Packed.run_sound table [.steps 23] h845 n

theorem h846 : Packed.run table [.right 1 50] z846 = some ⟨z847,50,0⟩ := by decide +kernel
theorem r846 (n : Nat) : run0 table (50*n+0) (z846.eval n) = some (z847.eval n) :=
  Packed.run_sound table [.right 1 50] h846 n

theorem h847 : Packed.run table [.steps 64] z847 = some ⟨z848,0,64⟩ := by decide +kernel
theorem r847 (n : Nat) : run0 table (0*n+64) (z847.eval n) = some (z848.eval n) :=
  Packed.run_sound table [.steps 64] h847 n

theorem part832 (n : Nat) : run0 table (588*n+591) (z832.eval n) = some (z848.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r832 n) (r833 n)) (affineJoin (r834 n) (r835 n))) (affineJoin (affineJoin (r836 n) (r837 n)) (affineJoin (r838 n) (r839 n)))) (affineJoin (affineJoin (affineJoin (r840 n) (r841 n)) (affineJoin (r842 n) (r843 n))) (affineJoin (affineJoin (r844 n) (r845 n)) (affineJoin (r846 n) (r847 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h560 : Packed.run table [.steps 64] z560 = some ⟨z561,0,64⟩ := by decide +kernel
theorem r560 (n : Nat) : run0 table (0*n+64) (z560.eval n) = some (z561.eval n) :=
  Packed.run_sound table [.steps 64] h560 n

theorem h561 : Packed.run table [.steps 37] z561 = some ⟨z562,0,37⟩ := by decide +kernel
theorem r561 (n : Nat) : run0 table (0*n+37) (z561.eval n) = some (z562.eval n) :=
  Packed.run_sound table [.steps 37] h561 n

theorem h562 : Packed.run table [.right 1 182] z562 = some ⟨z563,182,0⟩ := by decide +kernel
theorem r562 (n : Nat) : run0 table (182*n+0) (z562.eval n) = some (z563.eval n) :=
  Packed.run_sound table [.right 1 182] h562 n

theorem h563 : Packed.run table [.steps 23] z563 = some ⟨z564,0,23⟩ := by decide +kernel
theorem r563 (n : Nat) : run0 table (0*n+23) (z563.eval n) = some (z564.eval n) :=
  Packed.run_sound table [.steps 23] h563 n

theorem h564 : Packed.run table [.right 1 50] z564 = some ⟨z565,50,0⟩ := by decide +kernel
theorem r564 (n : Nat) : run0 table (50*n+0) (z564.eval n) = some (z565.eval n) :=
  Packed.run_sound table [.right 1 50] h564 n

theorem h565 : Packed.run table [.steps 64] z565 = some ⟨z566,0,64⟩ := by decide +kernel
theorem r565 (n : Nat) : run0 table (0*n+64) (z565.eval n) = some (z566.eval n) :=
  Packed.run_sound table [.steps 64] h565 n

theorem h566 : Packed.run table [.steps 42] z566 = some ⟨z567,0,42⟩ := by decide +kernel
theorem r566 (n : Nat) : run0 table (0*n+42) (z566.eval n) = some (z567.eval n) :=
  Packed.run_sound table [.steps 42] h566 n

theorem h567 : Packed.run table [.left 1 90] z567 = some ⟨z568,90,0⟩ := by decide +kernel
theorem r567 (n : Nat) : run0 table (90*n+0) (z567.eval n) = some (z568.eval n) :=
  Packed.run_sound table [.left 1 90] h567 n

theorem h568 : Packed.run table [.steps 33] z568 = some ⟨z569,0,33⟩ := by decide +kernel
theorem r568 (n : Nat) : run0 table (0*n+33) (z568.eval n) = some (z569.eval n) :=
  Packed.run_sound table [.steps 33] h568 n

theorem h569 : Packed.run table [.left 0 266] z569 = some ⟨z570,266,0⟩ := by decide +kernel
theorem r569 (n : Nat) : run0 table (266*n+0) (z569.eval n) = some (z570.eval n) :=
  Packed.run_sound table [.left 0 266] h569 n

theorem h570 : Packed.run table [.steps 64] z570 = some ⟨z571,0,64⟩ := by decide +kernel
theorem r570 (n : Nat) : run0 table (0*n+64) (z570.eval n) = some (z571.eval n) :=
  Packed.run_sound table [.steps 64] h570 n

theorem h571 : Packed.run table [.steps 64] z571 = some ⟨z572,0,64⟩ := by decide +kernel
theorem r571 (n : Nat) : run0 table (0*n+64) (z571.eval n) = some (z572.eval n) :=
  Packed.run_sound table [.steps 64] h571 n

theorem h572 : Packed.run table [.steps 64] z572 = some ⟨z573,0,64⟩ := by decide +kernel
theorem r572 (n : Nat) : run0 table (0*n+64) (z572.eval n) = some (z573.eval n) :=
  Packed.run_sound table [.steps 64] h572 n

theorem h573 : Packed.run table [.steps 58] z573 = some ⟨z574,0,58⟩ := by decide +kernel
theorem r573 (n : Nat) : run0 table (0*n+58) (z573.eval n) = some (z574.eval n) :=
  Packed.run_sound table [.steps 58] h573 n

theorem h574 : Packed.run table [.steps 64] z574 = some ⟨z575,0,64⟩ := by decide +kernel
theorem r574 (n : Nat) : run0 table (0*n+64) (z574.eval n) = some (z575.eval n) :=
  Packed.run_sound table [.steps 64] h574 n

theorem h575 : Packed.run table [.steps 64] z575 = some ⟨z576,0,64⟩ := by decide +kernel
theorem r575 (n : Nat) : run0 table (0*n+64) (z575.eval n) = some (z576.eval n) :=
  Packed.run_sound table [.steps 64] h575 n

theorem part560 (n : Nat) : run0 table (588*n+641) (z560.eval n) = some (z576.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r560 n) (r561 n)) (affineJoin (r562 n) (r563 n))) (affineJoin (affineJoin (r564 n) (r565 n)) (affineJoin (r566 n) (r567 n)))) (affineJoin (affineJoin (affineJoin (r568 n) (r569 n)) (affineJoin (r570 n) (r571 n))) (affineJoin (affineJoin (r572 n) (r573 n)) (affineJoin (r574 n) (r575 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

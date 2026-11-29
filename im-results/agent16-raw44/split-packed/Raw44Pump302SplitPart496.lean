import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h496 : Packed.run table [.steps 64] z496 = some ⟨z497,0,64⟩ := by decide +kernel
theorem r496 (n : Nat) : run0 table (0*n+64) (z496.eval n) = some (z497.eval n) :=
  Packed.run_sound table [.steps 64] h496 n

theorem h497 : Packed.run table [.steps 37] z497 = some ⟨z498,0,37⟩ := by decide +kernel
theorem r497 (n : Nat) : run0 table (0*n+37) (z497.eval n) = some (z498.eval n) :=
  Packed.run_sound table [.steps 37] h497 n

theorem h498 : Packed.run table [.right 1 255] z498 = some ⟨z499,255,0⟩ := by decide +kernel
theorem r498 (n : Nat) : run0 table (255*n+0) (z498.eval n) = some (z499.eval n) :=
  Packed.run_sound table [.right 1 255] h498 n

theorem h499 : Packed.run table [.steps 64] z499 = some ⟨z500,0,64⟩ := by decide +kernel
theorem r499 (n : Nat) : run0 table (0*n+64) (z499.eval n) = some (z500.eval n) :=
  Packed.run_sound table [.steps 64] h499 n

theorem h500 : Packed.run table [.steps 64] z500 = some ⟨z501,0,64⟩ := by decide +kernel
theorem r500 (n : Nat) : run0 table (0*n+64) (z500.eval n) = some (z501.eval n) :=
  Packed.run_sound table [.steps 64] h500 n

theorem h501 : Packed.run table [.steps 64] z501 = some ⟨z502,0,64⟩ := by decide +kernel
theorem r501 (n : Nat) : run0 table (0*n+64) (z501.eval n) = some (z502.eval n) :=
  Packed.run_sound table [.steps 64] h501 n

theorem h502 : Packed.run table [.steps 58] z502 = some ⟨z503,0,58⟩ := by decide +kernel
theorem r502 (n : Nat) : run0 table (0*n+58) (z502.eval n) = some (z503.eval n) :=
  Packed.run_sound table [.steps 58] h502 n

theorem h503 : Packed.run table [.steps 64] z503 = some ⟨z504,0,64⟩ := by decide +kernel
theorem r503 (n : Nat) : run0 table (0*n+64) (z503.eval n) = some (z504.eval n) :=
  Packed.run_sound table [.steps 64] h503 n

theorem h504 : Packed.run table [.steps 64] z504 = some ⟨z505,0,64⟩ := by decide +kernel
theorem r504 (n : Nat) : run0 table (0*n+64) (z504.eval n) = some (z505.eval n) :=
  Packed.run_sound table [.steps 64] h504 n

theorem h505 : Packed.run table [.steps 64] z505 = some ⟨z506,0,64⟩ := by decide +kernel
theorem r505 (n : Nat) : run0 table (0*n+64) (z505.eval n) = some (z506.eval n) :=
  Packed.run_sound table [.steps 64] h505 n

theorem h506 : Packed.run table [.steps 10] z506 = some ⟨z507,0,10⟩ := by decide +kernel
theorem r506 (n : Nat) : run0 table (0*n+10) (z506.eval n) = some (z507.eval n) :=
  Packed.run_sound table [.steps 10] h506 n

theorem h507 : Packed.run table [.left 0 405] z507 = some ⟨z508,405,0⟩ := by decide +kernel
theorem r507 (n : Nat) : run0 table (405*n+0) (z507.eval n) = some (z508.eval n) :=
  Packed.run_sound table [.left 0 405] h507 n

theorem h508 : Packed.run table [.steps 64] z508 = some ⟨z509,0,64⟩ := by decide +kernel
theorem r508 (n : Nat) : run0 table (0*n+64) (z508.eval n) = some (z509.eval n) :=
  Packed.run_sound table [.steps 64] h508 n

theorem h509 : Packed.run table [.steps 64] z509 = some ⟨z510,0,64⟩ := by decide +kernel
theorem r509 (n : Nat) : run0 table (0*n+64) (z509.eval n) = some (z510.eval n) :=
  Packed.run_sound table [.steps 64] h509 n

theorem h510 : Packed.run table [.steps 35] z510 = some ⟨z511,0,35⟩ := by decide +kernel
theorem r510 (n : Nat) : run0 table (0*n+35) (z510.eval n) = some (z511.eval n) :=
  Packed.run_sound table [.steps 35] h510 n

theorem h511 : Packed.run table [.right 2 255] z511 = some ⟨z512,255,0⟩ := by decide +kernel
theorem r511 (n : Nat) : run0 table (255*n+0) (z511.eval n) = some (z512.eval n) :=
  Packed.run_sound table [.right 2 255] h511 n

theorem part496 (n : Nat) : run0 table (915*n+716) (z496.eval n) = some (z512.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r496 n) (r497 n)) (affineJoin (r498 n) (r499 n))) (affineJoin (affineJoin (r500 n) (r501 n)) (affineJoin (r502 n) (r503 n)))) (affineJoin (affineJoin (affineJoin (r504 n) (r505 n)) (affineJoin (r506 n) (r507 n))) (affineJoin (affineJoin (r508 n) (r509 n)) (affineJoin (r510 n) (r511 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

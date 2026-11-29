import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h496 : Packed.run table [.steps 64] z496 = some ⟨z497,0,64⟩ := by decide +kernel
theorem r496 (n : Nat) : run0 table (0*n+64) (z496.eval n) = some (z497.eval n) :=
  Packed.run_sound table [.steps 64] h496 n

theorem h497 : Packed.run table [.steps 64] z497 = some ⟨z498,0,64⟩ := by decide +kernel
theorem r497 (n : Nat) : run0 table (0*n+64) (z497.eval n) = some (z498.eval n) :=
  Packed.run_sound table [.steps 64] h497 n

theorem h498 : Packed.run table [.steps 64] z498 = some ⟨z499,0,64⟩ := by decide +kernel
theorem r498 (n : Nat) : run0 table (0*n+64) (z498.eval n) = some (z499.eval n) :=
  Packed.run_sound table [.steps 64] h498 n

theorem h499 : Packed.run table [.steps 58] z499 = some ⟨z500,0,58⟩ := by decide +kernel
theorem r499 (n : Nat) : run0 table (0*n+58) (z499.eval n) = some (z500.eval n) :=
  Packed.run_sound table [.steps 58] h499 n

theorem h500 : Packed.run table [.steps 64] z500 = some ⟨z501,0,64⟩ := by decide +kernel
theorem r500 (n : Nat) : run0 table (0*n+64) (z500.eval n) = some (z501.eval n) :=
  Packed.run_sound table [.steps 64] h500 n

theorem h501 : Packed.run table [.steps 37] z501 = some ⟨z502,0,37⟩ := by decide +kernel
theorem r501 (n : Nat) : run0 table (0*n+37) (z501.eval n) = some (z502.eval n) :=
  Packed.run_sound table [.steps 37] h501 n

theorem h502 : Packed.run table [.right 1 182] z502 = some ⟨z503,182,0⟩ := by decide +kernel
theorem r502 (n : Nat) : run0 table (182*n+0) (z502.eval n) = some (z503.eval n) :=
  Packed.run_sound table [.right 1 182] h502 n

theorem h503 : Packed.run table [.steps 23] z503 = some ⟨z504,0,23⟩ := by decide +kernel
theorem r503 (n : Nat) : run0 table (0*n+23) (z503.eval n) = some (z504.eval n) :=
  Packed.run_sound table [.steps 23] h503 n

theorem h504 : Packed.run table [.right 1 50] z504 = some ⟨z505,50,0⟩ := by decide +kernel
theorem r504 (n : Nat) : run0 table (50*n+0) (z504.eval n) = some (z505.eval n) :=
  Packed.run_sound table [.right 1 50] h504 n

theorem h505 : Packed.run table [.steps 64] z505 = some ⟨z506,0,64⟩ := by decide +kernel
theorem r505 (n : Nat) : run0 table (0*n+64) (z505.eval n) = some (z506.eval n) :=
  Packed.run_sound table [.steps 64] h505 n

theorem h506 : Packed.run table [.steps 38] z506 = some ⟨z507,0,38⟩ := by decide +kernel
theorem r506 (n : Nat) : run0 table (0*n+38) (z506.eval n) = some (z507.eval n) :=
  Packed.run_sound table [.steps 38] h506 n

theorem h507 : Packed.run table [.left 1 90] z507 = some ⟨z508,90,0⟩ := by decide +kernel
theorem r507 (n : Nat) : run0 table (90*n+0) (z507.eval n) = some (z508.eval n) :=
  Packed.run_sound table [.left 1 90] h507 n

theorem h508 : Packed.run table [.steps 33] z508 = some ⟨z509,0,33⟩ := by decide +kernel
theorem r508 (n : Nat) : run0 table (0*n+33) (z508.eval n) = some (z509.eval n) :=
  Packed.run_sound table [.steps 33] h508 n

theorem h509 : Packed.run table [.left 0 266] z509 = some ⟨z510,266,0⟩ := by decide +kernel
theorem r509 (n : Nat) : run0 table (266*n+0) (z509.eval n) = some (z510.eval n) :=
  Packed.run_sound table [.left 0 266] h509 n

theorem h510 : Packed.run table [.steps 64] z510 = some ⟨z511,0,64⟩ := by decide +kernel
theorem r510 (n : Nat) : run0 table (0*n+64) (z510.eval n) = some (z511.eval n) :=
  Packed.run_sound table [.steps 64] h510 n

theorem h511 : Packed.run table [.steps 64] z511 = some ⟨z512,0,64⟩ := by decide +kernel
theorem r511 (n : Nat) : run0 table (0*n+64) (z511.eval n) = some (z512.eval n) :=
  Packed.run_sound table [.steps 64] h511 n

theorem part496 (n : Nat) : run0 table (588*n+637) (z496.eval n) = some (z512.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r496 n) (r497 n)) (affineJoin (r498 n) (r499 n))) (affineJoin (affineJoin (r500 n) (r501 n)) (affineJoin (r502 n) (r503 n)))) (affineJoin (affineJoin (affineJoin (r504 n) (r505 n)) (affineJoin (r506 n) (r507 n))) (affineJoin (affineJoin (r508 n) (r509 n)) (affineJoin (r510 n) (r511 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

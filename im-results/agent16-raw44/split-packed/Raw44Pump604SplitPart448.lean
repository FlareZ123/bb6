import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h448 : Packed.run table [.steps 58] z448 = some ⟨z449,0,58⟩ := by decide +kernel
theorem r448 (n : Nat) : run0 table (0*n+58) (z448.eval n) = some (z449.eval n) :=
  Packed.run_sound table [.steps 58] h448 n

theorem h449 : Packed.run table [.steps 64] z449 = some ⟨z450,0,64⟩ := by decide +kernel
theorem r449 (n : Nat) : run0 table (0*n+64) (z449.eval n) = some (z450.eval n) :=
  Packed.run_sound table [.steps 64] h449 n

theorem h450 : Packed.run table [.steps 23] z450 = some ⟨z451,0,23⟩ := by decide +kernel
theorem r450 (n : Nat) : run0 table (0*n+23) (z450.eval n) = some (z451.eval n) :=
  Packed.run_sound table [.steps 23] h450 n

theorem h451 : Packed.run table [.right 1 182] z451 = some ⟨z452,182,0⟩ := by decide +kernel
theorem r451 (n : Nat) : run0 table (182*n+0) (z451.eval n) = some (z452.eval n) :=
  Packed.run_sound table [.right 1 182] h451 n

theorem h452 : Packed.run table [.steps 23] z452 = some ⟨z453,0,23⟩ := by decide +kernel
theorem r452 (n : Nat) : run0 table (0*n+23) (z452.eval n) = some (z453.eval n) :=
  Packed.run_sound table [.steps 23] h452 n

theorem h453 : Packed.run table [.right 1 50] z453 = some ⟨z454,50,0⟩ := by decide +kernel
theorem r453 (n : Nat) : run0 table (50*n+0) (z453.eval n) = some (z454.eval n) :=
  Packed.run_sound table [.right 1 50] h453 n

theorem h454 : Packed.run table [.steps 64] z454 = some ⟨z455,0,64⟩ := by decide +kernel
theorem r454 (n : Nat) : run0 table (0*n+64) (z454.eval n) = some (z455.eval n) :=
  Packed.run_sound table [.steps 64] h454 n

theorem h455 : Packed.run table [.steps 28] z455 = some ⟨z456,0,28⟩ := by decide +kernel
theorem r455 (n : Nat) : run0 table (0*n+28) (z455.eval n) = some (z456.eval n) :=
  Packed.run_sound table [.steps 28] h455 n

theorem h456 : Packed.run table [.left 1 90] z456 = some ⟨z457,90,0⟩ := by decide +kernel
theorem r456 (n : Nat) : run0 table (90*n+0) (z456.eval n) = some (z457.eval n) :=
  Packed.run_sound table [.left 1 90] h456 n

theorem h457 : Packed.run table [.steps 33] z457 = some ⟨z458,0,33⟩ := by decide +kernel
theorem r457 (n : Nat) : run0 table (0*n+33) (z457.eval n) = some (z458.eval n) :=
  Packed.run_sound table [.steps 33] h457 n

theorem h458 : Packed.run table [.left 0 266] z458 = some ⟨z459,266,0⟩ := by decide +kernel
theorem r458 (n : Nat) : run0 table (266*n+0) (z458.eval n) = some (z459.eval n) :=
  Packed.run_sound table [.left 0 266] h458 n

theorem h459 : Packed.run table [.steps 64] z459 = some ⟨z460,0,64⟩ := by decide +kernel
theorem r459 (n : Nat) : run0 table (0*n+64) (z459.eval n) = some (z460.eval n) :=
  Packed.run_sound table [.steps 64] h459 n

theorem h460 : Packed.run table [.steps 64] z460 = some ⟨z461,0,64⟩ := by decide +kernel
theorem r460 (n : Nat) : run0 table (0*n+64) (z460.eval n) = some (z461.eval n) :=
  Packed.run_sound table [.steps 64] h460 n

theorem h461 : Packed.run table [.steps 64] z461 = some ⟨z462,0,64⟩ := by decide +kernel
theorem r461 (n : Nat) : run0 table (0*n+64) (z461.eval n) = some (z462.eval n) :=
  Packed.run_sound table [.steps 64] h461 n

theorem h462 : Packed.run table [.steps 58] z462 = some ⟨z463,0,58⟩ := by decide +kernel
theorem r462 (n : Nat) : run0 table (0*n+58) (z462.eval n) = some (z463.eval n) :=
  Packed.run_sound table [.steps 58] h462 n

theorem h463 : Packed.run table [.steps 64] z463 = some ⟨z464,0,64⟩ := by decide +kernel
theorem r463 (n : Nat) : run0 table (0*n+64) (z463.eval n) = some (z464.eval n) :=
  Packed.run_sound table [.steps 64] h463 n

theorem part448 (n : Nat) : run0 table (588*n+607) (z448.eval n) = some (z464.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r448 n) (r449 n)) (affineJoin (r450 n) (r451 n))) (affineJoin (affineJoin (r452 n) (r453 n)) (affineJoin (r454 n) (r455 n)))) (affineJoin (affineJoin (affineJoin (r456 n) (r457 n)) (affineJoin (r458 n) (r459 n))) (affineJoin (affineJoin (r460 n) (r461 n)) (affineJoin (r462 n) (r463 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

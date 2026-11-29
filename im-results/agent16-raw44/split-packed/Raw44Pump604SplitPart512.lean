import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h512 : Packed.run table [.steps 64] z512 = some ⟨z513,0,64⟩ := by decide +kernel
theorem r512 (n : Nat) : run0 table (0*n+64) (z512.eval n) = some (z513.eval n) :=
  Packed.run_sound table [.steps 64] h512 n

theorem h513 : Packed.run table [.steps 58] z513 = some ⟨z514,0,58⟩ := by decide +kernel
theorem r513 (n : Nat) : run0 table (0*n+58) (z513.eval n) = some (z514.eval n) :=
  Packed.run_sound table [.steps 58] h513 n

theorem h514 : Packed.run table [.steps 64] z514 = some ⟨z515,0,64⟩ := by decide +kernel
theorem r514 (n : Nat) : run0 table (0*n+64) (z514.eval n) = some (z515.eval n) :=
  Packed.run_sound table [.steps 64] h514 n

theorem h515 : Packed.run table [.steps 55] z515 = some ⟨z516,0,55⟩ := by decide +kernel
theorem r515 (n : Nat) : run0 table (0*n+55) (z515.eval n) = some (z516.eval n) :=
  Packed.run_sound table [.steps 55] h515 n

theorem h516 : Packed.run table [.right 1 182] z516 = some ⟨z517,182,0⟩ := by decide +kernel
theorem r516 (n : Nat) : run0 table (182*n+0) (z516.eval n) = some (z517.eval n) :=
  Packed.run_sound table [.right 1 182] h516 n

theorem h517 : Packed.run table [.steps 23] z517 = some ⟨z518,0,23⟩ := by decide +kernel
theorem r517 (n : Nat) : run0 table (0*n+23) (z517.eval n) = some (z518.eval n) :=
  Packed.run_sound table [.steps 23] h517 n

theorem h518 : Packed.run table [.right 1 50] z518 = some ⟨z519,50,0⟩ := by decide +kernel
theorem r518 (n : Nat) : run0 table (50*n+0) (z518.eval n) = some (z519.eval n) :=
  Packed.run_sound table [.right 1 50] h518 n

theorem h519 : Packed.run table [.steps 64] z519 = some ⟨z520,0,64⟩ := by decide +kernel
theorem r519 (n : Nat) : run0 table (0*n+64) (z519.eval n) = some (z520.eval n) :=
  Packed.run_sound table [.steps 64] h519 n

theorem h520 : Packed.run table [.steps 38] z520 = some ⟨z521,0,38⟩ := by decide +kernel
theorem r520 (n : Nat) : run0 table (0*n+38) (z520.eval n) = some (z521.eval n) :=
  Packed.run_sound table [.steps 38] h520 n

theorem h521 : Packed.run table [.left 1 90] z521 = some ⟨z522,90,0⟩ := by decide +kernel
theorem r521 (n : Nat) : run0 table (90*n+0) (z521.eval n) = some (z522.eval n) :=
  Packed.run_sound table [.left 1 90] h521 n

theorem h522 : Packed.run table [.steps 33] z522 = some ⟨z523,0,33⟩ := by decide +kernel
theorem r522 (n : Nat) : run0 table (0*n+33) (z522.eval n) = some (z523.eval n) :=
  Packed.run_sound table [.steps 33] h522 n

theorem h523 : Packed.run table [.left 0 266] z523 = some ⟨z524,266,0⟩ := by decide +kernel
theorem r523 (n : Nat) : run0 table (266*n+0) (z523.eval n) = some (z524.eval n) :=
  Packed.run_sound table [.left 0 266] h523 n

theorem h524 : Packed.run table [.steps 64] z524 = some ⟨z525,0,64⟩ := by decide +kernel
theorem r524 (n : Nat) : run0 table (0*n+64) (z524.eval n) = some (z525.eval n) :=
  Packed.run_sound table [.steps 64] h524 n

theorem h525 : Packed.run table [.steps 64] z525 = some ⟨z526,0,64⟩ := by decide +kernel
theorem r525 (n : Nat) : run0 table (0*n+64) (z525.eval n) = some (z526.eval n) :=
  Packed.run_sound table [.steps 64] h525 n

theorem h526 : Packed.run table [.steps 64] z526 = some ⟨z527,0,64⟩ := by decide +kernel
theorem r526 (n : Nat) : run0 table (0*n+64) (z526.eval n) = some (z527.eval n) :=
  Packed.run_sound table [.steps 64] h526 n

theorem h527 : Packed.run table [.steps 58] z527 = some ⟨z528,0,58⟩ := by decide +kernel
theorem r527 (n : Nat) : run0 table (0*n+58) (z527.eval n) = some (z528.eval n) :=
  Packed.run_sound table [.steps 58] h527 n

theorem part512 (n : Nat) : run0 table (588*n+649) (z512.eval n) = some (z528.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r512 n) (r513 n)) (affineJoin (r514 n) (r515 n))) (affineJoin (affineJoin (r516 n) (r517 n)) (affineJoin (r518 n) (r519 n)))) (affineJoin (affineJoin (affineJoin (r520 n) (r521 n)) (affineJoin (r522 n) (r523 n))) (affineJoin (affineJoin (r524 n) (r525 n)) (affineJoin (r526 n) (r527 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h544 : Packed.run table [.steps 64] z544 = some ⟨z545,0,64⟩ := by decide +kernel
theorem r544 (n : Nat) : run0 table (0*n+64) (z544.eval n) = some (z545.eval n) :=
  Packed.run_sound table [.steps 64] h544 n

theorem h545 : Packed.run table [.steps 64] z545 = some ⟨z546,0,64⟩ := by decide +kernel
theorem r545 (n : Nat) : run0 table (0*n+64) (z545.eval n) = some (z546.eval n) :=
  Packed.run_sound table [.steps 64] h545 n

theorem h546 : Packed.run table [.steps 23] z546 = some ⟨z547,0,23⟩ := by decide +kernel
theorem r546 (n : Nat) : run0 table (0*n+23) (z546.eval n) = some (z547.eval n) :=
  Packed.run_sound table [.steps 23] h546 n

theorem h547 : Packed.run table [.right 1 182] z547 = some ⟨z548,182,0⟩ := by decide +kernel
theorem r547 (n : Nat) : run0 table (182*n+0) (z547.eval n) = some (z548.eval n) :=
  Packed.run_sound table [.right 1 182] h547 n

theorem h548 : Packed.run table [.steps 23] z548 = some ⟨z549,0,23⟩ := by decide +kernel
theorem r548 (n : Nat) : run0 table (0*n+23) (z548.eval n) = some (z549.eval n) :=
  Packed.run_sound table [.steps 23] h548 n

theorem h549 : Packed.run table [.right 1 50] z549 = some ⟨z550,50,0⟩ := by decide +kernel
theorem r549 (n : Nat) : run0 table (50*n+0) (z549.eval n) = some (z550.eval n) :=
  Packed.run_sound table [.right 1 50] h549 n

theorem h550 : Packed.run table [.steps 64] z550 = some ⟨z551,0,64⟩ := by decide +kernel
theorem r550 (n : Nat) : run0 table (0*n+64) (z550.eval n) = some (z551.eval n) :=
  Packed.run_sound table [.steps 64] h550 n

theorem h551 : Packed.run table [.steps 38] z551 = some ⟨z552,0,38⟩ := by decide +kernel
theorem r551 (n : Nat) : run0 table (0*n+38) (z551.eval n) = some (z552.eval n) :=
  Packed.run_sound table [.steps 38] h551 n

theorem h552 : Packed.run table [.left 1 90] z552 = some ⟨z553,90,0⟩ := by decide +kernel
theorem r552 (n : Nat) : run0 table (90*n+0) (z552.eval n) = some (z553.eval n) :=
  Packed.run_sound table [.left 1 90] h552 n

theorem h553 : Packed.run table [.steps 33] z553 = some ⟨z554,0,33⟩ := by decide +kernel
theorem r553 (n : Nat) : run0 table (0*n+33) (z553.eval n) = some (z554.eval n) :=
  Packed.run_sound table [.steps 33] h553 n

theorem h554 : Packed.run table [.left 0 266] z554 = some ⟨z555,266,0⟩ := by decide +kernel
theorem r554 (n : Nat) : run0 table (266*n+0) (z554.eval n) = some (z555.eval n) :=
  Packed.run_sound table [.left 0 266] h554 n

theorem h555 : Packed.run table [.steps 64] z555 = some ⟨z556,0,64⟩ := by decide +kernel
theorem r555 (n : Nat) : run0 table (0*n+64) (z555.eval n) = some (z556.eval n) :=
  Packed.run_sound table [.steps 64] h555 n

theorem h556 : Packed.run table [.steps 64] z556 = some ⟨z557,0,64⟩ := by decide +kernel
theorem r556 (n : Nat) : run0 table (0*n+64) (z556.eval n) = some (z557.eval n) :=
  Packed.run_sound table [.steps 64] h556 n

theorem h557 : Packed.run table [.steps 64] z557 = some ⟨z558,0,64⟩ := by decide +kernel
theorem r557 (n : Nat) : run0 table (0*n+64) (z557.eval n) = some (z558.eval n) :=
  Packed.run_sound table [.steps 64] h557 n

theorem h558 : Packed.run table [.steps 58] z558 = some ⟨z559,0,58⟩ := by decide +kernel
theorem r558 (n : Nat) : run0 table (0*n+58) (z558.eval n) = some (z559.eval n) :=
  Packed.run_sound table [.steps 58] h558 n

theorem h559 : Packed.run table [.steps 64] z559 = some ⟨z560,0,64⟩ := by decide +kernel
theorem r559 (n : Nat) : run0 table (0*n+64) (z559.eval n) = some (z560.eval n) :=
  Packed.run_sound table [.steps 64] h559 n

theorem part544 (n : Nat) : run0 table (588*n+623) (z544.eval n) = some (z560.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r544 n) (r545 n)) (affineJoin (r546 n) (r547 n))) (affineJoin (affineJoin (r548 n) (r549 n)) (affineJoin (r550 n) (r551 n)))) (affineJoin (affineJoin (affineJoin (r552 n) (r553 n)) (affineJoin (r554 n) (r555 n))) (affineJoin (affineJoin (r556 n) (r557 n)) (affineJoin (r558 n) (r559 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

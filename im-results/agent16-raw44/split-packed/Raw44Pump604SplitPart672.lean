import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h672 : Packed.run table [.right 1 182] z672 = some ⟨z673,182,0⟩ := by decide +kernel
theorem r672 (n : Nat) : run0 table (182*n+0) (z672.eval n) = some (z673.eval n) :=
  Packed.run_sound table [.right 1 182] h672 n

theorem h673 : Packed.run table [.steps 23] z673 = some ⟨z674,0,23⟩ := by decide +kernel
theorem r673 (n : Nat) : run0 table (0*n+23) (z673.eval n) = some (z674.eval n) :=
  Packed.run_sound table [.steps 23] h673 n

theorem h674 : Packed.run table [.right 1 50] z674 = some ⟨z675,50,0⟩ := by decide +kernel
theorem r674 (n : Nat) : run0 table (50*n+0) (z674.eval n) = some (z675.eval n) :=
  Packed.run_sound table [.right 1 50] h674 n

theorem h675 : Packed.run table [.steps 64] z675 = some ⟨z676,0,64⟩ := by decide +kernel
theorem r675 (n : Nat) : run0 table (0*n+64) (z675.eval n) = some (z676.eval n) :=
  Packed.run_sound table [.steps 64] h675 n

theorem h676 : Packed.run table [.steps 52] z676 = some ⟨z677,0,52⟩ := by decide +kernel
theorem r676 (n : Nat) : run0 table (0*n+52) (z676.eval n) = some (z677.eval n) :=
  Packed.run_sound table [.steps 52] h676 n

theorem h677 : Packed.run table [.left 1 90] z677 = some ⟨z678,90,0⟩ := by decide +kernel
theorem r677 (n : Nat) : run0 table (90*n+0) (z677.eval n) = some (z678.eval n) :=
  Packed.run_sound table [.left 1 90] h677 n

theorem h678 : Packed.run table [.steps 33] z678 = some ⟨z679,0,33⟩ := by decide +kernel
theorem r678 (n : Nat) : run0 table (0*n+33) (z678.eval n) = some (z679.eval n) :=
  Packed.run_sound table [.steps 33] h678 n

theorem h679 : Packed.run table [.left 0 266] z679 = some ⟨z680,266,0⟩ := by decide +kernel
theorem r679 (n : Nat) : run0 table (266*n+0) (z679.eval n) = some (z680.eval n) :=
  Packed.run_sound table [.left 0 266] h679 n

theorem h680 : Packed.run table [.steps 64] z680 = some ⟨z681,0,64⟩ := by decide +kernel
theorem r680 (n : Nat) : run0 table (0*n+64) (z680.eval n) = some (z681.eval n) :=
  Packed.run_sound table [.steps 64] h680 n

theorem h681 : Packed.run table [.steps 64] z681 = some ⟨z682,0,64⟩ := by decide +kernel
theorem r681 (n : Nat) : run0 table (0*n+64) (z681.eval n) = some (z682.eval n) :=
  Packed.run_sound table [.steps 64] h681 n

theorem h682 : Packed.run table [.steps 64] z682 = some ⟨z683,0,64⟩ := by decide +kernel
theorem r682 (n : Nat) : run0 table (0*n+64) (z682.eval n) = some (z683.eval n) :=
  Packed.run_sound table [.steps 64] h682 n

theorem h683 : Packed.run table [.steps 58] z683 = some ⟨z684,0,58⟩ := by decide +kernel
theorem r683 (n : Nat) : run0 table (0*n+58) (z683.eval n) = some (z684.eval n) :=
  Packed.run_sound table [.steps 58] h683 n

theorem h684 : Packed.run table [.steps 64] z684 = some ⟨z685,0,64⟩ := by decide +kernel
theorem r684 (n : Nat) : run0 table (0*n+64) (z684.eval n) = some (z685.eval n) :=
  Packed.run_sound table [.steps 64] h684 n

theorem h685 : Packed.run table [.steps 64] z685 = some ⟨z686,0,64⟩ := by decide +kernel
theorem r685 (n : Nat) : run0 table (0*n+64) (z685.eval n) = some (z686.eval n) :=
  Packed.run_sound table [.steps 64] h685 n

theorem h686 : Packed.run table [.steps 55] z686 = some ⟨z687,0,55⟩ := by decide +kernel
theorem r686 (n : Nat) : run0 table (0*n+55) (z686.eval n) = some (z687.eval n) :=
  Packed.run_sound table [.steps 55] h686 n

theorem h687 : Packed.run table [.right 1 182] z687 = some ⟨z688,182,0⟩ := by decide +kernel
theorem r687 (n : Nat) : run0 table (182*n+0) (z687.eval n) = some (z688.eval n) :=
  Packed.run_sound table [.right 1 182] h687 n

theorem part672 (n : Nat) : run0 table (770*n+605) (z672.eval n) = some (z688.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r672 n) (r673 n)) (affineJoin (r674 n) (r675 n))) (affineJoin (affineJoin (r676 n) (r677 n)) (affineJoin (r678 n) (r679 n)))) (affineJoin (affineJoin (affineJoin (r680 n) (r681 n)) (affineJoin (r682 n) (r683 n))) (affineJoin (affineJoin (r684 n) (r685 n)) (affineJoin (r686 n) (r687 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

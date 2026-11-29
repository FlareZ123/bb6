import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h608 : Packed.run table [.steps 52] z608 = some ⟨z609,0,52⟩ := by decide +kernel
theorem r608 (n : Nat) : run0 table (0*n+52) (z608.eval n) = some (z609.eval n) :=
  Packed.run_sound table [.steps 52] h608 n

theorem h609 : Packed.run table [.left 1 90] z609 = some ⟨z610,90,0⟩ := by decide +kernel
theorem r609 (n : Nat) : run0 table (90*n+0) (z609.eval n) = some (z610.eval n) :=
  Packed.run_sound table [.left 1 90] h609 n

theorem h610 : Packed.run table [.steps 33] z610 = some ⟨z611,0,33⟩ := by decide +kernel
theorem r610 (n : Nat) : run0 table (0*n+33) (z610.eval n) = some (z611.eval n) :=
  Packed.run_sound table [.steps 33] h610 n

theorem h611 : Packed.run table [.left 0 266] z611 = some ⟨z612,266,0⟩ := by decide +kernel
theorem r611 (n : Nat) : run0 table (266*n+0) (z611.eval n) = some (z612.eval n) :=
  Packed.run_sound table [.left 0 266] h611 n

theorem h612 : Packed.run table [.steps 64] z612 = some ⟨z613,0,64⟩ := by decide +kernel
theorem r612 (n : Nat) : run0 table (0*n+64) (z612.eval n) = some (z613.eval n) :=
  Packed.run_sound table [.steps 64] h612 n

theorem h613 : Packed.run table [.steps 64] z613 = some ⟨z614,0,64⟩ := by decide +kernel
theorem r613 (n : Nat) : run0 table (0*n+64) (z613.eval n) = some (z614.eval n) :=
  Packed.run_sound table [.steps 64] h613 n

theorem h614 : Packed.run table [.steps 64] z614 = some ⟨z615,0,64⟩ := by decide +kernel
theorem r614 (n : Nat) : run0 table (0*n+64) (z614.eval n) = some (z615.eval n) :=
  Packed.run_sound table [.steps 64] h614 n

theorem h615 : Packed.run table [.steps 58] z615 = some ⟨z616,0,58⟩ := by decide +kernel
theorem r615 (n : Nat) : run0 table (0*n+58) (z615.eval n) = some (z616.eval n) :=
  Packed.run_sound table [.steps 58] h615 n

theorem h616 : Packed.run table [.steps 64] z616 = some ⟨z617,0,64⟩ := by decide +kernel
theorem r616 (n : Nat) : run0 table (0*n+64) (z616.eval n) = some (z617.eval n) :=
  Packed.run_sound table [.steps 64] h616 n

theorem h617 : Packed.run table [.steps 64] z617 = some ⟨z618,0,64⟩ := by decide +kernel
theorem r617 (n : Nat) : run0 table (0*n+64) (z617.eval n) = some (z618.eval n) :=
  Packed.run_sound table [.steps 64] h617 n

theorem h618 : Packed.run table [.steps 23] z618 = some ⟨z619,0,23⟩ := by decide +kernel
theorem r618 (n : Nat) : run0 table (0*n+23) (z618.eval n) = some (z619.eval n) :=
  Packed.run_sound table [.steps 23] h618 n

theorem h619 : Packed.run table [.right 1 182] z619 = some ⟨z620,182,0⟩ := by decide +kernel
theorem r619 (n : Nat) : run0 table (182*n+0) (z619.eval n) = some (z620.eval n) :=
  Packed.run_sound table [.right 1 182] h619 n

theorem h620 : Packed.run table [.steps 23] z620 = some ⟨z621,0,23⟩ := by decide +kernel
theorem r620 (n : Nat) : run0 table (0*n+23) (z620.eval n) = some (z621.eval n) :=
  Packed.run_sound table [.steps 23] h620 n

theorem h621 : Packed.run table [.right 1 50] z621 = some ⟨z622,50,0⟩ := by decide +kernel
theorem r621 (n : Nat) : run0 table (50*n+0) (z621.eval n) = some (z622.eval n) :=
  Packed.run_sound table [.right 1 50] h621 n

theorem h622 : Packed.run table [.steps 64] z622 = some ⟨z623,0,64⟩ := by decide +kernel
theorem r622 (n : Nat) : run0 table (0*n+64) (z622.eval n) = some (z623.eval n) :=
  Packed.run_sound table [.steps 64] h622 n

theorem h623 : Packed.run table [.steps 52] z623 = some ⟨z624,0,52⟩ := by decide +kernel
theorem r623 (n : Nat) : run0 table (0*n+52) (z623.eval n) = some (z624.eval n) :=
  Packed.run_sound table [.steps 52] h623 n

theorem part608 (n : Nat) : run0 table (588*n+625) (z608.eval n) = some (z624.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r608 n) (r609 n)) (affineJoin (r610 n) (r611 n))) (affineJoin (affineJoin (r612 n) (r613 n)) (affineJoin (r614 n) (r615 n)))) (affineJoin (affineJoin (affineJoin (r616 n) (r617 n)) (affineJoin (r618 n) (r619 n))) (affineJoin (affineJoin (r620 n) (r621 n)) (affineJoin (r622 n) (r623 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

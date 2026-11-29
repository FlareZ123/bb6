import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h720 : Packed.run table [.steps 23] z720 = some ⟨z721,0,23⟩ := by decide +kernel
theorem r720 (n : Nat) : run0 table (0*n+23) (z720.eval n) = some (z721.eval n) :=
  Packed.run_sound table [.steps 23] h720 n

theorem h721 : Packed.run table [.right 1 182] z721 = some ⟨z722,182,0⟩ := by decide +kernel
theorem r721 (n : Nat) : run0 table (182*n+0) (z721.eval n) = some (z722.eval n) :=
  Packed.run_sound table [.right 1 182] h721 n

theorem h722 : Packed.run table [.steps 23] z722 = some ⟨z723,0,23⟩ := by decide +kernel
theorem r722 (n : Nat) : run0 table (0*n+23) (z722.eval n) = some (z723.eval n) :=
  Packed.run_sound table [.steps 23] h722 n

theorem h723 : Packed.run table [.right 1 50] z723 = some ⟨z724,50,0⟩ := by decide +kernel
theorem r723 (n : Nat) : run0 table (50*n+0) (z723.eval n) = some (z724.eval n) :=
  Packed.run_sound table [.right 1 50] h723 n

theorem h724 : Packed.run table [.steps 64] z724 = some ⟨z725,0,64⟩ := by decide +kernel
theorem r724 (n : Nat) : run0 table (0*n+64) (z724.eval n) = some (z725.eval n) :=
  Packed.run_sound table [.steps 64] h724 n

theorem h725 : Packed.run table [.steps 64] z725 = some ⟨z726,0,64⟩ := by decide +kernel
theorem r725 (n : Nat) : run0 table (0*n+64) (z725.eval n) = some (z726.eval n) :=
  Packed.run_sound table [.steps 64] h725 n

theorem h726 : Packed.run table [.steps 2] z726 = some ⟨z727,0,2⟩ := by decide +kernel
theorem r726 (n : Nat) : run0 table (0*n+2) (z726.eval n) = some (z727.eval n) :=
  Packed.run_sound table [.steps 2] h726 n

theorem h727 : Packed.run table [.left 1 90] z727 = some ⟨z728,90,0⟩ := by decide +kernel
theorem r727 (n : Nat) : run0 table (90*n+0) (z727.eval n) = some (z728.eval n) :=
  Packed.run_sound table [.left 1 90] h727 n

theorem h728 : Packed.run table [.steps 33] z728 = some ⟨z729,0,33⟩ := by decide +kernel
theorem r728 (n : Nat) : run0 table (0*n+33) (z728.eval n) = some (z729.eval n) :=
  Packed.run_sound table [.steps 33] h728 n

theorem h729 : Packed.run table [.left 0 266] z729 = some ⟨z730,266,0⟩ := by decide +kernel
theorem r729 (n : Nat) : run0 table (266*n+0) (z729.eval n) = some (z730.eval n) :=
  Packed.run_sound table [.left 0 266] h729 n

theorem h730 : Packed.run table [.steps 64] z730 = some ⟨z731,0,64⟩ := by decide +kernel
theorem r730 (n : Nat) : run0 table (0*n+64) (z730.eval n) = some (z731.eval n) :=
  Packed.run_sound table [.steps 64] h730 n

theorem h731 : Packed.run table [.steps 64] z731 = some ⟨z732,0,64⟩ := by decide +kernel
theorem r731 (n : Nat) : run0 table (0*n+64) (z731.eval n) = some (z732.eval n) :=
  Packed.run_sound table [.steps 64] h731 n

theorem h732 : Packed.run table [.steps 64] z732 = some ⟨z733,0,64⟩ := by decide +kernel
theorem r732 (n : Nat) : run0 table (0*n+64) (z732.eval n) = some (z733.eval n) :=
  Packed.run_sound table [.steps 64] h732 n

theorem h733 : Packed.run table [.steps 58] z733 = some ⟨z734,0,58⟩ := by decide +kernel
theorem r733 (n : Nat) : run0 table (0*n+58) (z733.eval n) = some (z734.eval n) :=
  Packed.run_sound table [.steps 58] h733 n

theorem h734 : Packed.run table [.steps 64] z734 = some ⟨z735,0,64⟩ := by decide +kernel
theorem r734 (n : Nat) : run0 table (0*n+64) (z734.eval n) = some (z735.eval n) :=
  Packed.run_sound table [.steps 64] h734 n

theorem h735 : Packed.run table [.steps 64] z735 = some ⟨z736,0,64⟩ := by decide +kernel
theorem r735 (n : Nat) : run0 table (0*n+64) (z735.eval n) = some (z736.eval n) :=
  Packed.run_sound table [.steps 64] h735 n

theorem part720 (n : Nat) : run0 table (588*n+587) (z720.eval n) = some (z736.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r720 n) (r721 n)) (affineJoin (r722 n) (r723 n))) (affineJoin (affineJoin (r724 n) (r725 n)) (affineJoin (r726 n) (r727 n)))) (affineJoin (affineJoin (affineJoin (r728 n) (r729 n)) (affineJoin (r730 n) (r731 n))) (affineJoin (affineJoin (r732 n) (r733 n)) (affineJoin (r734 n) (r735 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

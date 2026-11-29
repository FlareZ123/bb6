import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h784 : Packed.run table [.right 1 182] z784 = some ⟨z785,182,0⟩ := by decide +kernel
theorem r784 (n : Nat) : run0 table (182*n+0) (z784.eval n) = some (z785.eval n) :=
  Packed.run_sound table [.right 1 182] h784 n

theorem h785 : Packed.run table [.steps 23] z785 = some ⟨z786,0,23⟩ := by decide +kernel
theorem r785 (n : Nat) : run0 table (0*n+23) (z785.eval n) = some (z786.eval n) :=
  Packed.run_sound table [.steps 23] h785 n

theorem h786 : Packed.run table [.right 1 50] z786 = some ⟨z787,50,0⟩ := by decide +kernel
theorem r786 (n : Nat) : run0 table (50*n+0) (z786.eval n) = some (z787.eval n) :=
  Packed.run_sound table [.right 1 50] h786 n

theorem h787 : Packed.run table [.steps 64] z787 = some ⟨z788,0,64⟩ := by decide +kernel
theorem r787 (n : Nat) : run0 table (0*n+64) (z787.eval n) = some (z788.eval n) :=
  Packed.run_sound table [.steps 64] h787 n

theorem h788 : Packed.run table [.steps 64] z788 = some ⟨z789,0,64⟩ := by decide +kernel
theorem r788 (n : Nat) : run0 table (0*n+64) (z788.eval n) = some (z789.eval n) :=
  Packed.run_sound table [.steps 64] h788 n

theorem h789 : Packed.run table [.steps 2] z789 = some ⟨z790,0,2⟩ := by decide +kernel
theorem r789 (n : Nat) : run0 table (0*n+2) (z789.eval n) = some (z790.eval n) :=
  Packed.run_sound table [.steps 2] h789 n

theorem h790 : Packed.run table [.left 1 90] z790 = some ⟨z791,90,0⟩ := by decide +kernel
theorem r790 (n : Nat) : run0 table (90*n+0) (z790.eval n) = some (z791.eval n) :=
  Packed.run_sound table [.left 1 90] h790 n

theorem h791 : Packed.run table [.steps 33] z791 = some ⟨z792,0,33⟩ := by decide +kernel
theorem r791 (n : Nat) : run0 table (0*n+33) (z791.eval n) = some (z792.eval n) :=
  Packed.run_sound table [.steps 33] h791 n

theorem h792 : Packed.run table [.left 0 266] z792 = some ⟨z793,266,0⟩ := by decide +kernel
theorem r792 (n : Nat) : run0 table (266*n+0) (z792.eval n) = some (z793.eval n) :=
  Packed.run_sound table [.left 0 266] h792 n

theorem h793 : Packed.run table [.steps 64] z793 = some ⟨z794,0,64⟩ := by decide +kernel
theorem r793 (n : Nat) : run0 table (0*n+64) (z793.eval n) = some (z794.eval n) :=
  Packed.run_sound table [.steps 64] h793 n

theorem h794 : Packed.run table [.steps 64] z794 = some ⟨z795,0,64⟩ := by decide +kernel
theorem r794 (n : Nat) : run0 table (0*n+64) (z794.eval n) = some (z795.eval n) :=
  Packed.run_sound table [.steps 64] h794 n

theorem h795 : Packed.run table [.steps 64] z795 = some ⟨z796,0,64⟩ := by decide +kernel
theorem r795 (n : Nat) : run0 table (0*n+64) (z795.eval n) = some (z796.eval n) :=
  Packed.run_sound table [.steps 64] h795 n

theorem h796 : Packed.run table [.steps 58] z796 = some ⟨z797,0,58⟩ := by decide +kernel
theorem r796 (n : Nat) : run0 table (0*n+58) (z796.eval n) = some (z797.eval n) :=
  Packed.run_sound table [.steps 58] h796 n

theorem h797 : Packed.run table [.steps 64] z797 = some ⟨z798,0,64⟩ := by decide +kernel
theorem r797 (n : Nat) : run0 table (0*n+64) (z797.eval n) = some (z798.eval n) :=
  Packed.run_sound table [.steps 64] h797 n

theorem h798 : Packed.run table [.steps 64] z798 = some ⟨z799,0,64⟩ := by decide +kernel
theorem r798 (n : Nat) : run0 table (0*n+64) (z798.eval n) = some (z799.eval n) :=
  Packed.run_sound table [.steps 64] h798 n

theorem h799 : Packed.run table [.steps 64] z799 = some ⟨z800,0,64⟩ := by decide +kernel
theorem r799 (n : Nat) : run0 table (0*n+64) (z799.eval n) = some (z800.eval n) :=
  Packed.run_sound table [.steps 64] h799 n

theorem part784 (n : Nat) : run0 table (588*n+628) (z784.eval n) = some (z800.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r784 n) (r785 n)) (affineJoin (r786 n) (r787 n))) (affineJoin (affineJoin (r788 n) (r789 n)) (affineJoin (r790 n) (r791 n)))) (affineJoin (affineJoin (affineJoin (r792 n) (r793 n)) (affineJoin (r794 n) (r795 n))) (affineJoin (affineJoin (r796 n) (r797 n)) (affineJoin (r798 n) (r799 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

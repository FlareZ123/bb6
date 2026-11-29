import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h848 : Packed.run table [.steps 64] z848 = some ⟨z849,0,64⟩ := by decide +kernel
theorem r848 (n : Nat) : run0 table (0*n+64) (z848.eval n) = some (z849.eval n) :=
  Packed.run_sound table [.steps 64] h848 n

theorem h849 : Packed.run table [.steps 62] z849 = some ⟨z850,0,62⟩ := by decide +kernel
theorem r849 (n : Nat) : run0 table (0*n+62) (z849.eval n) = some (z850.eval n) :=
  Packed.run_sound table [.steps 62] h849 n

theorem h850 : Packed.run table [.left 1 90] z850 = some ⟨z851,90,0⟩ := by decide +kernel
theorem r850 (n : Nat) : run0 table (90*n+0) (z850.eval n) = some (z851.eval n) :=
  Packed.run_sound table [.left 1 90] h850 n

theorem h851 : Packed.run table [.steps 33] z851 = some ⟨z852,0,33⟩ := by decide +kernel
theorem r851 (n : Nat) : run0 table (0*n+33) (z851.eval n) = some (z852.eval n) :=
  Packed.run_sound table [.steps 33] h851 n

theorem h852 : Packed.run table [.left 0 266] z852 = some ⟨z853,266,0⟩ := by decide +kernel
theorem r852 (n : Nat) : run0 table (266*n+0) (z852.eval n) = some (z853.eval n) :=
  Packed.run_sound table [.left 0 266] h852 n

theorem h853 : Packed.run table [.steps 64] z853 = some ⟨z854,0,64⟩ := by decide +kernel
theorem r853 (n : Nat) : run0 table (0*n+64) (z853.eval n) = some (z854.eval n) :=
  Packed.run_sound table [.steps 64] h853 n

theorem h854 : Packed.run table [.steps 64] z854 = some ⟨z855,0,64⟩ := by decide +kernel
theorem r854 (n : Nat) : run0 table (0*n+64) (z854.eval n) = some (z855.eval n) :=
  Packed.run_sound table [.steps 64] h854 n

theorem h855 : Packed.run table [.steps 64] z855 = some ⟨z856,0,64⟩ := by decide +kernel
theorem r855 (n : Nat) : run0 table (0*n+64) (z855.eval n) = some (z856.eval n) :=
  Packed.run_sound table [.steps 64] h855 n

theorem h856 : Packed.run table [.steps 58] z856 = some ⟨z857,0,58⟩ := by decide +kernel
theorem r856 (n : Nat) : run0 table (0*n+58) (z856.eval n) = some (z857.eval n) :=
  Packed.run_sound table [.steps 58] h856 n

theorem h857 : Packed.run table [.steps 64] z857 = some ⟨z858,0,64⟩ := by decide +kernel
theorem r857 (n : Nat) : run0 table (0*n+64) (z857.eval n) = some (z858.eval n) :=
  Packed.run_sound table [.steps 64] h857 n

theorem h858 : Packed.run table [.steps 64] z858 = some ⟨z859,0,64⟩ := by decide +kernel
theorem r858 (n : Nat) : run0 table (0*n+64) (z858.eval n) = some (z859.eval n) :=
  Packed.run_sound table [.steps 64] h858 n

theorem h859 : Packed.run table [.steps 64] z859 = some ⟨z860,0,64⟩ := by decide +kernel
theorem r859 (n : Nat) : run0 table (0*n+64) (z859.eval n) = some (z860.eval n) :=
  Packed.run_sound table [.steps 64] h859 n

theorem h860 : Packed.run table [.steps 37] z860 = some ⟨z861,0,37⟩ := by decide +kernel
theorem r860 (n : Nat) : run0 table (0*n+37) (z860.eval n) = some (z861.eval n) :=
  Packed.run_sound table [.steps 37] h860 n

theorem h861 : Packed.run table [.right 1 182] z861 = some ⟨z862,182,0⟩ := by decide +kernel
theorem r861 (n : Nat) : run0 table (182*n+0) (z861.eval n) = some (z862.eval n) :=
  Packed.run_sound table [.right 1 182] h861 n

theorem h862 : Packed.run table [.steps 23] z862 = some ⟨z863,0,23⟩ := by decide +kernel
theorem r862 (n : Nat) : run0 table (0*n+23) (z862.eval n) = some (z863.eval n) :=
  Packed.run_sound table [.steps 23] h862 n

theorem h863 : Packed.run table [.right 1 50] z863 = some ⟨z864,50,0⟩ := by decide +kernel
theorem r863 (n : Nat) : run0 table (50*n+0) (z863.eval n) = some (z864.eval n) :=
  Packed.run_sound table [.right 1 50] h863 n

theorem part848 (n : Nat) : run0 table (588*n+661) (z848.eval n) = some (z864.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r848 n) (r849 n)) (affineJoin (r850 n) (r851 n))) (affineJoin (affineJoin (r852 n) (r853 n)) (affineJoin (r854 n) (r855 n)))) (affineJoin (affineJoin (affineJoin (r856 n) (r857 n)) (affineJoin (r858 n) (r859 n))) (affineJoin (affineJoin (r860 n) (r861 n)) (affineJoin (r862 n) (r863 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

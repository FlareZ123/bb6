import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h864 : Packed.run table [.steps 64] z864 = some ⟨z865,0,64⟩ := by decide +kernel
theorem r864 (n : Nat) : run0 table (0*n+64) (z864.eval n) = some (z865.eval n) :=
  Packed.run_sound table [.steps 64] h864 n

theorem h865 : Packed.run table [.steps 64] z865 = some ⟨z866,0,64⟩ := by decide +kernel
theorem r865 (n : Nat) : run0 table (0*n+64) (z865.eval n) = some (z866.eval n) :=
  Packed.run_sound table [.steps 64] h865 n

theorem h866 : Packed.run table [.steps 16] z866 = some ⟨z867,0,16⟩ := by decide +kernel
theorem r866 (n : Nat) : run0 table (0*n+16) (z866.eval n) = some (z867.eval n) :=
  Packed.run_sound table [.steps 16] h866 n

theorem h867 : Packed.run table [.left 1 90] z867 = some ⟨z868,90,0⟩ := by decide +kernel
theorem r867 (n : Nat) : run0 table (90*n+0) (z867.eval n) = some (z868.eval n) :=
  Packed.run_sound table [.left 1 90] h867 n

theorem h868 : Packed.run table [.steps 33] z868 = some ⟨z869,0,33⟩ := by decide +kernel
theorem r868 (n : Nat) : run0 table (0*n+33) (z868.eval n) = some (z869.eval n) :=
  Packed.run_sound table [.steps 33] h868 n

theorem h869 : Packed.run table [.left 0 266] z869 = some ⟨z870,266,0⟩ := by decide +kernel
theorem r869 (n : Nat) : run0 table (266*n+0) (z869.eval n) = some (z870.eval n) :=
  Packed.run_sound table [.left 0 266] h869 n

theorem h870 : Packed.run table [.steps 64] z870 = some ⟨z871,0,64⟩ := by decide +kernel
theorem r870 (n : Nat) : run0 table (0*n+64) (z870.eval n) = some (z871.eval n) :=
  Packed.run_sound table [.steps 64] h870 n

theorem h871 : Packed.run table [.steps 64] z871 = some ⟨z872,0,64⟩ := by decide +kernel
theorem r871 (n : Nat) : run0 table (0*n+64) (z871.eval n) = some (z872.eval n) :=
  Packed.run_sound table [.steps 64] h871 n

theorem h872 : Packed.run table [.steps 64] z872 = some ⟨z873,0,64⟩ := by decide +kernel
theorem r872 (n : Nat) : run0 table (0*n+64) (z872.eval n) = some (z873.eval n) :=
  Packed.run_sound table [.steps 64] h872 n

theorem h873 : Packed.run table [.steps 58] z873 = some ⟨z874,0,58⟩ := by decide +kernel
theorem r873 (n : Nat) : run0 table (0*n+58) (z873.eval n) = some (z874.eval n) :=
  Packed.run_sound table [.steps 58] h873 n

theorem h874 : Packed.run table [.steps 64] z874 = some ⟨z875,0,64⟩ := by decide +kernel
theorem r874 (n : Nat) : run0 table (0*n+64) (z874.eval n) = some (z875.eval n) :=
  Packed.run_sound table [.steps 64] h874 n

theorem h875 : Packed.run table [.steps 64] z875 = some ⟨z876,0,64⟩ := by decide +kernel
theorem r875 (n : Nat) : run0 table (0*n+64) (z875.eval n) = some (z876.eval n) :=
  Packed.run_sound table [.steps 64] h875 n

theorem h876 : Packed.run table [.steps 64] z876 = some ⟨z877,0,64⟩ := by decide +kernel
theorem r876 (n : Nat) : run0 table (0*n+64) (z876.eval n) = some (z877.eval n) :=
  Packed.run_sound table [.steps 64] h876 n

theorem h877 : Packed.run table [.steps 55] z877 = some ⟨z878,0,55⟩ := by decide +kernel
theorem r877 (n : Nat) : run0 table (0*n+55) (z877.eval n) = some (z878.eval n) :=
  Packed.run_sound table [.steps 55] h877 n

theorem h878 : Packed.run table [.right 1 182] z878 = some ⟨z879,182,0⟩ := by decide +kernel
theorem r878 (n : Nat) : run0 table (182*n+0) (z878.eval n) = some (z879.eval n) :=
  Packed.run_sound table [.right 1 182] h878 n

theorem h879 : Packed.run table [.steps 23] z879 = some ⟨z880,0,23⟩ := by decide +kernel
theorem r879 (n : Nat) : run0 table (0*n+23) (z879.eval n) = some (z880.eval n) :=
  Packed.run_sound table [.steps 23] h879 n

theorem part864 (n : Nat) : run0 table (538*n+697) (z864.eval n) = some (z880.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r864 n) (r865 n)) (affineJoin (r866 n) (r867 n))) (affineJoin (affineJoin (r868 n) (r869 n)) (affineJoin (r870 n) (r871 n)))) (affineJoin (affineJoin (affineJoin (r872 n) (r873 n)) (affineJoin (r874 n) (r875 n))) (affineJoin (affineJoin (r876 n) (r877 n)) (affineJoin (r878 n) (r879 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h992 : Packed.run table [.steps 64] z992 = some ⟨z993,0,64⟩ := by decide +kernel
theorem r992 (n : Nat) : run0 table (0*n+64) (z992.eval n) = some (z993.eval n) :=
  Packed.run_sound table [.steps 64] h992 n

theorem h993 : Packed.run table [.steps 64] z993 = some ⟨z994,0,64⟩ := by decide +kernel
theorem r993 (n : Nat) : run0 table (0*n+64) (z993.eval n) = some (z994.eval n) :=
  Packed.run_sound table [.steps 64] h993 n

theorem h994 : Packed.run table [.steps 64] z994 = some ⟨z995,0,64⟩ := by decide +kernel
theorem r994 (n : Nat) : run0 table (0*n+64) (z994.eval n) = some (z995.eval n) :=
  Packed.run_sound table [.steps 64] h994 n

theorem h995 : Packed.run table [.steps 58] z995 = some ⟨z996,0,58⟩ := by decide +kernel
theorem r995 (n : Nat) : run0 table (0*n+58) (z995.eval n) = some (z996.eval n) :=
  Packed.run_sound table [.steps 58] h995 n

theorem h996 : Packed.run table [.steps 64] z996 = some ⟨z997,0,64⟩ := by decide +kernel
theorem r996 (n : Nat) : run0 table (0*n+64) (z996.eval n) = some (z997.eval n) :=
  Packed.run_sound table [.steps 64] h996 n

theorem h997 : Packed.run table [.steps 64] z997 = some ⟨z998,0,64⟩ := by decide +kernel
theorem r997 (n : Nat) : run0 table (0*n+64) (z997.eval n) = some (z998.eval n) :=
  Packed.run_sound table [.steps 64] h997 n

theorem h998 : Packed.run table [.steps 64] z998 = some ⟨z999,0,64⟩ := by decide +kernel
theorem r998 (n : Nat) : run0 table (0*n+64) (z998.eval n) = some (z999.eval n) :=
  Packed.run_sound table [.steps 64] h998 n

theorem h999 : Packed.run table [.steps 58] z999 = some ⟨z1000,0,58⟩ := by decide +kernel
theorem r999 (n : Nat) : run0 table (0*n+58) (z999.eval n) = some (z1000.eval n) :=
  Packed.run_sound table [.steps 58] h999 n

theorem h1000 : Packed.run table [.steps 29] z1000 = some ⟨z1001,0,29⟩ := by decide +kernel
theorem r1000 (n : Nat) : run0 table (0*n+29) (z1000.eval n) = some (z1001.eval n) :=
  Packed.run_sound table [.steps 29] h1000 n

theorem h1001 : Packed.run table [.right 1 182] z1001 = some ⟨z1002,182,0⟩ := by decide +kernel
theorem r1001 (n : Nat) : run0 table (182*n+0) (z1001.eval n) = some (z1002.eval n) :=
  Packed.run_sound table [.right 1 182] h1001 n

theorem h1002 : Packed.run table [.steps 23] z1002 = some ⟨z1003,0,23⟩ := by decide +kernel
theorem r1002 (n : Nat) : run0 table (0*n+23) (z1002.eval n) = some (z1003.eval n) :=
  Packed.run_sound table [.steps 23] h1002 n

theorem h1003 : Packed.run table [.right 1 50] z1003 = some ⟨z1004,50,0⟩ := by decide +kernel
theorem r1003 (n : Nat) : run0 table (50*n+0) (z1003.eval n) = some (z1004.eval n) :=
  Packed.run_sound table [.right 1 50] h1003 n

theorem h1004 : Packed.run table [.steps 64] z1004 = some ⟨z1005,0,64⟩ := by decide +kernel
theorem r1004 (n : Nat) : run0 table (0*n+64) (z1004.eval n) = some (z1005.eval n) :=
  Packed.run_sound table [.steps 64] h1004 n

theorem h1005 : Packed.run table [.steps 64] z1005 = some ⟨z1006,0,64⟩ := by decide +kernel
theorem r1005 (n : Nat) : run0 table (0*n+64) (z1005.eval n) = some (z1006.eval n) :=
  Packed.run_sound table [.steps 64] h1005 n

theorem h1006 : Packed.run table [.steps 30] z1006 = some ⟨z1007,0,30⟩ := by decide +kernel
theorem r1006 (n : Nat) : run0 table (0*n+30) (z1006.eval n) = some (z1007.eval n) :=
  Packed.run_sound table [.steps 30] h1006 n

theorem h1007 : Packed.run table [.left 1 90] z1007 = some ⟨z1008,90,0⟩ := by decide +kernel
theorem r1007 (n : Nat) : run0 table (90*n+0) (z1007.eval n) = some (z1008.eval n) :=
  Packed.run_sound table [.left 1 90] h1007 n

theorem part992 (n : Nat) : run0 table (322*n+710) (z992.eval n) = some (z1008.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r992 n) (r993 n)) (affineJoin (r994 n) (r995 n))) (affineJoin (affineJoin (r996 n) (r997 n)) (affineJoin (r998 n) (r999 n)))) (affineJoin (affineJoin (affineJoin (r1000 n) (r1001 n)) (affineJoin (r1002 n) (r1003 n))) (affineJoin (affineJoin (r1004 n) (r1005 n)) (affineJoin (r1006 n) (r1007 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

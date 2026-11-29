import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h960 : Packed.run table [.steps 64] z960 = some ⟨z961,0,64⟩ := by decide +kernel
theorem r960 (n : Nat) : run0 table (0*n+64) (z960.eval n) = some (z961.eval n) :=
  Packed.run_sound table [.steps 64] h960 n

theorem h961 : Packed.run table [.steps 58] z961 = some ⟨z962,0,58⟩ := by decide +kernel
theorem r961 (n : Nat) : run0 table (0*n+58) (z961.eval n) = some (z962.eval n) :=
  Packed.run_sound table [.steps 58] h961 n

theorem h962 : Packed.run table [.steps 3] z962 = some ⟨z963,0,3⟩ := by decide +kernel
theorem r962 (n : Nat) : run0 table (0*n+3) (z962.eval n) = some (z963.eval n) :=
  Packed.run_sound table [.steps 3] h962 n

theorem h963 : Packed.run table [.right 1 182] z963 = some ⟨z964,182,0⟩ := by decide +kernel
theorem r963 (n : Nat) : run0 table (182*n+0) (z963.eval n) = some (z964.eval n) :=
  Packed.run_sound table [.right 1 182] h963 n

theorem h964 : Packed.run table [.steps 23] z964 = some ⟨z965,0,23⟩ := by decide +kernel
theorem r964 (n : Nat) : run0 table (0*n+23) (z964.eval n) = some (z965.eval n) :=
  Packed.run_sound table [.steps 23] h964 n

theorem h965 : Packed.run table [.right 1 50] z965 = some ⟨z966,50,0⟩ := by decide +kernel
theorem r965 (n : Nat) : run0 table (50*n+0) (z965.eval n) = some (z966.eval n) :=
  Packed.run_sound table [.right 1 50] h965 n

theorem h966 : Packed.run table [.steps 64] z966 = some ⟨z967,0,64⟩ := by decide +kernel
theorem r966 (n : Nat) : run0 table (0*n+64) (z966.eval n) = some (z967.eval n) :=
  Packed.run_sound table [.steps 64] h966 n

theorem h967 : Packed.run table [.steps 64] z967 = some ⟨z968,0,64⟩ := by decide +kernel
theorem r967 (n : Nat) : run0 table (0*n+64) (z967.eval n) = some (z968.eval n) :=
  Packed.run_sound table [.steps 64] h967 n

theorem h968 : Packed.run table [.steps 20] z968 = some ⟨z969,0,20⟩ := by decide +kernel
theorem r968 (n : Nat) : run0 table (0*n+20) (z968.eval n) = some (z969.eval n) :=
  Packed.run_sound table [.steps 20] h968 n

theorem h969 : Packed.run table [.left 1 90] z969 = some ⟨z970,90,0⟩ := by decide +kernel
theorem r969 (n : Nat) : run0 table (90*n+0) (z969.eval n) = some (z970.eval n) :=
  Packed.run_sound table [.left 1 90] h969 n

theorem h970 : Packed.run table [.steps 33] z970 = some ⟨z971,0,33⟩ := by decide +kernel
theorem r970 (n : Nat) : run0 table (0*n+33) (z970.eval n) = some (z971.eval n) :=
  Packed.run_sound table [.steps 33] h970 n

theorem h971 : Packed.run table [.left 0 266] z971 = some ⟨z972,266,0⟩ := by decide +kernel
theorem r971 (n : Nat) : run0 table (266*n+0) (z971.eval n) = some (z972.eval n) :=
  Packed.run_sound table [.left 0 266] h971 n

theorem h972 : Packed.run table [.steps 64] z972 = some ⟨z973,0,64⟩ := by decide +kernel
theorem r972 (n : Nat) : run0 table (0*n+64) (z972.eval n) = some (z973.eval n) :=
  Packed.run_sound table [.steps 64] h972 n

theorem h973 : Packed.run table [.steps 64] z973 = some ⟨z974,0,64⟩ := by decide +kernel
theorem r973 (n : Nat) : run0 table (0*n+64) (z973.eval n) = some (z974.eval n) :=
  Packed.run_sound table [.steps 64] h973 n

theorem h974 : Packed.run table [.steps 64] z974 = some ⟨z975,0,64⟩ := by decide +kernel
theorem r974 (n : Nat) : run0 table (0*n+64) (z974.eval n) = some (z975.eval n) :=
  Packed.run_sound table [.steps 64] h974 n

theorem h975 : Packed.run table [.steps 58] z975 = some ⟨z976,0,58⟩ := by decide +kernel
theorem r975 (n : Nat) : run0 table (0*n+58) (z975.eval n) = some (z976.eval n) :=
  Packed.run_sound table [.steps 58] h975 n

theorem part960 (n : Nat) : run0 table (588*n+579) (z960.eval n) = some (z976.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r960 n) (r961 n)) (affineJoin (r962 n) (r963 n))) (affineJoin (affineJoin (r964 n) (r965 n)) (affineJoin (r966 n) (r967 n)))) (affineJoin (affineJoin (affineJoin (r968 n) (r969 n)) (affineJoin (r970 n) (r971 n))) (affineJoin (affineJoin (r972 n) (r973 n)) (affineJoin (r974 n) (r975 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h944 : Packed.run table [.steps 64] z944 = some ⟨z945,0,64⟩ := by decide +kernel
theorem r944 (n : Nat) : run0 table (0*n+64) (z944.eval n) = some (z945.eval n) :=
  Packed.run_sound table [.steps 64] h944 n

theorem h945 : Packed.run table [.steps 58] z945 = some ⟨z946,0,58⟩ := by decide +kernel
theorem r945 (n : Nat) : run0 table (0*n+58) (z945.eval n) = some (z946.eval n) :=
  Packed.run_sound table [.steps 58] h945 n

theorem h946 : Packed.run table [.steps 64] z946 = some ⟨z947,0,64⟩ := by decide +kernel
theorem r946 (n : Nat) : run0 table (0*n+64) (z946.eval n) = some (z947.eval n) :=
  Packed.run_sound table [.steps 64] h946 n

theorem h947 : Packed.run table [.steps 64] z947 = some ⟨z948,0,64⟩ := by decide +kernel
theorem r947 (n : Nat) : run0 table (0*n+64) (z947.eval n) = some (z948.eval n) :=
  Packed.run_sound table [.steps 64] h947 n

theorem h948 : Packed.run table [.steps 64] z948 = some ⟨z949,0,64⟩ := by decide +kernel
theorem r948 (n : Nat) : run0 table (0*n+64) (z948.eval n) = some (z949.eval n) :=
  Packed.run_sound table [.steps 64] h948 n

theorem h949 : Packed.run table [.steps 58] z949 = some ⟨z950,0,58⟩ := by decide +kernel
theorem r949 (n : Nat) : run0 table (0*n+58) (z949.eval n) = some (z950.eval n) :=
  Packed.run_sound table [.steps 58] h949 n

theorem h950 : Packed.run table [.steps 64] z950 = some ⟨z951,0,64⟩ := by decide +kernel
theorem r950 (n : Nat) : run0 table (0*n+64) (z950.eval n) = some (z951.eval n) :=
  Packed.run_sound table [.steps 64] h950 n

theorem h951 : Packed.run table [.steps 64] z951 = some ⟨z952,0,64⟩ := by decide +kernel
theorem r951 (n : Nat) : run0 table (0*n+64) (z951.eval n) = some (z952.eval n) :=
  Packed.run_sound table [.steps 64] h951 n

theorem h952 : Packed.run table [.steps 64] z952 = some ⟨z953,0,64⟩ := by decide +kernel
theorem r952 (n : Nat) : run0 table (0*n+64) (z952.eval n) = some (z953.eval n) :=
  Packed.run_sound table [.steps 64] h952 n

theorem h953 : Packed.run table [.steps 58] z953 = some ⟨z954,0,58⟩ := by decide +kernel
theorem r953 (n : Nat) : run0 table (0*n+58) (z953.eval n) = some (z954.eval n) :=
  Packed.run_sound table [.steps 58] h953 n

theorem h954 : Packed.run table [.steps 64] z954 = some ⟨z955,0,64⟩ := by decide +kernel
theorem r954 (n : Nat) : run0 table (0*n+64) (z954.eval n) = some (z955.eval n) :=
  Packed.run_sound table [.steps 64] h954 n

theorem h955 : Packed.run table [.steps 64] z955 = some ⟨z956,0,64⟩ := by decide +kernel
theorem r955 (n : Nat) : run0 table (0*n+64) (z955.eval n) = some (z956.eval n) :=
  Packed.run_sound table [.steps 64] h955 n

theorem h956 : Packed.run table [.steps 64] z956 = some ⟨z957,0,64⟩ := by decide +kernel
theorem r956 (n : Nat) : run0 table (0*n+64) (z956.eval n) = some (z957.eval n) :=
  Packed.run_sound table [.steps 64] h956 n

theorem h957 : Packed.run table [.steps 58] z957 = some ⟨z958,0,58⟩ := by decide +kernel
theorem r957 (n : Nat) : run0 table (0*n+58) (z957.eval n) = some (z958.eval n) :=
  Packed.run_sound table [.steps 58] h957 n

theorem h958 : Packed.run table [.steps 64] z958 = some ⟨z959,0,64⟩ := by decide +kernel
theorem r958 (n : Nat) : run0 table (0*n+64) (z958.eval n) = some (z959.eval n) :=
  Packed.run_sound table [.steps 64] h958 n

theorem h959 : Packed.run table [.steps 64] z959 = some ⟨z960,0,64⟩ := by decide +kernel
theorem r959 (n : Nat) : run0 table (0*n+64) (z959.eval n) = some (z960.eval n) :=
  Packed.run_sound table [.steps 64] h959 n

theorem part944 (n : Nat) : run0 table (0*n+1000) (z944.eval n) = some (z960.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r944 n) (r945 n)) (affineJoin (r946 n) (r947 n))) (affineJoin (affineJoin (r948 n) (r949 n)) (affineJoin (r950 n) (r951 n)))) (affineJoin (affineJoin (affineJoin (r952 n) (r953 n)) (affineJoin (r954 n) (r955 n))) (affineJoin (affineJoin (r956 n) (r957 n)) (affineJoin (r958 n) (r959 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

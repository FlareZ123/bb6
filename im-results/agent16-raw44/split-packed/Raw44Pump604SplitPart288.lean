import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h288 : Packed.run table [.left 0 266] z288 = some ⟨z289,266,0⟩ := by decide +kernel
theorem r288 (n : Nat) : run0 table (266*n+0) (z288.eval n) = some (z289.eval n) :=
  Packed.run_sound table [.left 0 266] h288 n

theorem h289 : Packed.run table [.steps 64] z289 = some ⟨z290,0,64⟩ := by decide +kernel
theorem r289 (n : Nat) : run0 table (0*n+64) (z289.eval n) = some (z290.eval n) :=
  Packed.run_sound table [.steps 64] h289 n

theorem h290 : Packed.run table [.steps 64] z290 = some ⟨z291,0,64⟩ := by decide +kernel
theorem r290 (n : Nat) : run0 table (0*n+64) (z290.eval n) = some (z291.eval n) :=
  Packed.run_sound table [.steps 64] h290 n

theorem h291 : Packed.run table [.steps 64] z291 = some ⟨z292,0,64⟩ := by decide +kernel
theorem r291 (n : Nat) : run0 table (0*n+64) (z291.eval n) = some (z292.eval n) :=
  Packed.run_sound table [.steps 64] h291 n

theorem h292 : Packed.run table [.steps 58] z292 = some ⟨z293,0,58⟩ := by decide +kernel
theorem r292 (n : Nat) : run0 table (0*n+58) (z292.eval n) = some (z293.eval n) :=
  Packed.run_sound table [.steps 58] h292 n

theorem h293 : Packed.run table [.steps 23] z293 = some ⟨z294,0,23⟩ := by decide +kernel
theorem r293 (n : Nat) : run0 table (0*n+23) (z293.eval n) = some (z294.eval n) :=
  Packed.run_sound table [.steps 23] h293 n

theorem h294 : Packed.run table [.right 1 182] z294 = some ⟨z295,182,0⟩ := by decide +kernel
theorem r294 (n : Nat) : run0 table (182*n+0) (z294.eval n) = some (z295.eval n) :=
  Packed.run_sound table [.right 1 182] h294 n

theorem h295 : Packed.run table [.steps 23] z295 = some ⟨z296,0,23⟩ := by decide +kernel
theorem r295 (n : Nat) : run0 table (0*n+23) (z295.eval n) = some (z296.eval n) :=
  Packed.run_sound table [.steps 23] h295 n

theorem h296 : Packed.run table [.right 1 50] z296 = some ⟨z297,50,0⟩ := by decide +kernel
theorem r296 (n : Nat) : run0 table (50*n+0) (z296.eval n) = some (z297.eval n) :=
  Packed.run_sound table [.right 1 50] h296 n

theorem h297 : Packed.run table [.steps 64] z297 = some ⟨z298,0,64⟩ := by decide +kernel
theorem r297 (n : Nat) : run0 table (0*n+64) (z297.eval n) = some (z298.eval n) :=
  Packed.run_sound table [.steps 64] h297 n

theorem h298 : Packed.run table [.steps 10] z298 = some ⟨z299,0,10⟩ := by decide +kernel
theorem r298 (n : Nat) : run0 table (0*n+10) (z298.eval n) = some (z299.eval n) :=
  Packed.run_sound table [.steps 10] h298 n

theorem h299 : Packed.run table [.left 1 90] z299 = some ⟨z300,90,0⟩ := by decide +kernel
theorem r299 (n : Nat) : run0 table (90*n+0) (z299.eval n) = some (z300.eval n) :=
  Packed.run_sound table [.left 1 90] h299 n

theorem h300 : Packed.run table [.steps 33] z300 = some ⟨z301,0,33⟩ := by decide +kernel
theorem r300 (n : Nat) : run0 table (0*n+33) (z300.eval n) = some (z301.eval n) :=
  Packed.run_sound table [.steps 33] h300 n

theorem h301 : Packed.run table [.left 0 266] z301 = some ⟨z302,266,0⟩ := by decide +kernel
theorem r301 (n : Nat) : run0 table (266*n+0) (z301.eval n) = some (z302.eval n) :=
  Packed.run_sound table [.left 0 266] h301 n

theorem h302 : Packed.run table [.steps 64] z302 = some ⟨z303,0,64⟩ := by decide +kernel
theorem r302 (n : Nat) : run0 table (0*n+64) (z302.eval n) = some (z303.eval n) :=
  Packed.run_sound table [.steps 64] h302 n

theorem h303 : Packed.run table [.steps 64] z303 = some ⟨z304,0,64⟩ := by decide +kernel
theorem r303 (n : Nat) : run0 table (0*n+64) (z303.eval n) = some (z304.eval n) :=
  Packed.run_sound table [.steps 64] h303 n

theorem part288 (n : Nat) : run0 table (854*n+531) (z288.eval n) = some (z304.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r288 n) (r289 n)) (affineJoin (r290 n) (r291 n))) (affineJoin (affineJoin (r292 n) (r293 n)) (affineJoin (r294 n) (r295 n)))) (affineJoin (affineJoin (affineJoin (r296 n) (r297 n)) (affineJoin (r298 n) (r299 n))) (affineJoin (affineJoin (r300 n) (r301 n)) (affineJoin (r302 n) (r303 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

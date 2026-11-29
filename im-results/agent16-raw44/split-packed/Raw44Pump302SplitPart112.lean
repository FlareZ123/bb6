import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h112 : Packed.run table [.steps 20] z112 = some ⟨z113,0,20⟩ := by decide +kernel
theorem r112 (n : Nat) : run0 table (0*n+20) (z112.eval n) = some (z113.eval n) :=
  Packed.run_sound table [.steps 20] h112 n

theorem h113 : Packed.run table [.left 0 405] z113 = some ⟨z114,405,0⟩ := by decide +kernel
theorem r113 (n : Nat) : run0 table (405*n+0) (z113.eval n) = some (z114.eval n) :=
  Packed.run_sound table [.left 0 405] h113 n

theorem h114 : Packed.run table [.steps 64] z114 = some ⟨z115,0,64⟩ := by decide +kernel
theorem r114 (n : Nat) : run0 table (0*n+64) (z114.eval n) = some (z115.eval n) :=
  Packed.run_sound table [.steps 64] h114 n

theorem h115 : Packed.run table [.steps 64] z115 = some ⟨z116,0,64⟩ := by decide +kernel
theorem r115 (n : Nat) : run0 table (0*n+64) (z115.eval n) = some (z116.eval n) :=
  Packed.run_sound table [.steps 64] h115 n

theorem h116 : Packed.run table [.steps 35] z116 = some ⟨z117,0,35⟩ := by decide +kernel
theorem r116 (n : Nat) : run0 table (0*n+35) (z116.eval n) = some (z117.eval n) :=
  Packed.run_sound table [.steps 35] h116 n

theorem h117 : Packed.run table [.right 2 255] z117 = some ⟨z118,255,0⟩ := by decide +kernel
theorem r117 (n : Nat) : run0 table (255*n+0) (z117.eval n) = some (z118.eval n) :=
  Packed.run_sound table [.right 2 255] h117 n

theorem h118 : Packed.run table [.steps 64] z118 = some ⟨z119,0,64⟩ := by decide +kernel
theorem r118 (n : Nat) : run0 table (0*n+64) (z118.eval n) = some (z119.eval n) :=
  Packed.run_sound table [.steps 64] h118 n

theorem h119 : Packed.run table [.steps 64] z119 = some ⟨z120,0,64⟩ := by decide +kernel
theorem r119 (n : Nat) : run0 table (0*n+64) (z119.eval n) = some (z120.eval n) :=
  Packed.run_sound table [.steps 64] h119 n

theorem h120 : Packed.run table [.steps 64] z120 = some ⟨z121,0,64⟩ := by decide +kernel
theorem r120 (n : Nat) : run0 table (0*n+64) (z120.eval n) = some (z121.eval n) :=
  Packed.run_sound table [.steps 64] h120 n

theorem h121 : Packed.run table [.steps 55] z121 = some ⟨z122,0,55⟩ := by decide +kernel
theorem r121 (n : Nat) : run0 table (0*n+55) (z121.eval n) = some (z122.eval n) :=
  Packed.run_sound table [.steps 55] h121 n

theorem h122 : Packed.run table [.left 0 405] z122 = some ⟨z123,405,0⟩ := by decide +kernel
theorem r122 (n : Nat) : run0 table (405*n+0) (z122.eval n) = some (z123.eval n) :=
  Packed.run_sound table [.left 0 405] h122 n

theorem h123 : Packed.run table [.steps 64] z123 = some ⟨z124,0,64⟩ := by decide +kernel
theorem r123 (n : Nat) : run0 table (0*n+64) (z123.eval n) = some (z124.eval n) :=
  Packed.run_sound table [.steps 64] h123 n

theorem h124 : Packed.run table [.steps 64] z124 = some ⟨z125,0,64⟩ := by decide +kernel
theorem r124 (n : Nat) : run0 table (0*n+64) (z124.eval n) = some (z125.eval n) :=
  Packed.run_sound table [.steps 64] h124 n

theorem h125 : Packed.run table [.steps 37] z125 = some ⟨z126,0,37⟩ := by decide +kernel
theorem r125 (n : Nat) : run0 table (0*n+37) (z125.eval n) = some (z126.eval n) :=
  Packed.run_sound table [.steps 37] h125 n

theorem h126 : Packed.run table [.right 1 255] z126 = some ⟨z127,255,0⟩ := by decide +kernel
theorem r126 (n : Nat) : run0 table (255*n+0) (z126.eval n) = some (z127.eval n) :=
  Packed.run_sound table [.right 1 255] h126 n

theorem h127 : Packed.run table [.steps 64] z127 = some ⟨z128,0,64⟩ := by decide +kernel
theorem r127 (n : Nat) : run0 table (0*n+64) (z127.eval n) = some (z128.eval n) :=
  Packed.run_sound table [.steps 64] h127 n

theorem part112 (n : Nat) : run0 table (1320*n+659) (z112.eval n) = some (z128.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r112 n) (r113 n)) (affineJoin (r114 n) (r115 n))) (affineJoin (affineJoin (r116 n) (r117 n)) (affineJoin (r118 n) (r119 n)))) (affineJoin (affineJoin (affineJoin (r120 n) (r121 n)) (affineJoin (r122 n) (r123 n))) (affineJoin (affineJoin (r124 n) (r125 n)) (affineJoin (r126 n) (r127 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

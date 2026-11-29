import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h128 : Packed.run table [.steps 58] z128 = some ⟨z129,0,58⟩ := by decide +kernel
theorem r128 (n : Nat) : run0 table (0*n+58) (z128.eval n) = some (z129.eval n) :=
  Packed.run_sound table [.steps 58] h128 n

theorem h129 : Packed.run table [.steps 64] z129 = some ⟨z130,0,64⟩ := by decide +kernel
theorem r129 (n : Nat) : run0 table (0*n+64) (z129.eval n) = some (z130.eval n) :=
  Packed.run_sound table [.steps 64] h129 n

theorem h130 : Packed.run table [.steps 64] z130 = some ⟨z131,0,64⟩ := by decide +kernel
theorem r130 (n : Nat) : run0 table (0*n+64) (z130.eval n) = some (z131.eval n) :=
  Packed.run_sound table [.steps 64] h130 n

theorem h131 : Packed.run table [.steps 55] z131 = some ⟨z132,0,55⟩ := by decide +kernel
theorem r131 (n : Nat) : run0 table (0*n+55) (z131.eval n) = some (z132.eval n) :=
  Packed.run_sound table [.steps 55] h131 n

theorem h132 : Packed.run table [.right 1 182] z132 = some ⟨z133,182,0⟩ := by decide +kernel
theorem r132 (n : Nat) : run0 table (182*n+0) (z132.eval n) = some (z133.eval n) :=
  Packed.run_sound table [.right 1 182] h132 n

theorem h133 : Packed.run table [.steps 23] z133 = some ⟨z134,0,23⟩ := by decide +kernel
theorem r133 (n : Nat) : run0 table (0*n+23) (z133.eval n) = some (z134.eval n) :=
  Packed.run_sound table [.steps 23] h133 n

theorem h134 : Packed.run table [.right 1 50] z134 = some ⟨z135,50,0⟩ := by decide +kernel
theorem r134 (n : Nat) : run0 table (50*n+0) (z134.eval n) = some (z135.eval n) :=
  Packed.run_sound table [.right 1 50] h134 n

theorem h135 : Packed.run table [.steps 46] z135 = some ⟨z136,0,46⟩ := by decide +kernel
theorem r135 (n : Nat) : run0 table (0*n+46) (z135.eval n) = some (z136.eval n) :=
  Packed.run_sound table [.steps 46] h135 n

theorem h136 : Packed.run table [.left 1 90] z136 = some ⟨z137,90,0⟩ := by decide +kernel
theorem r136 (n : Nat) : run0 table (90*n+0) (z136.eval n) = some (z137.eval n) :=
  Packed.run_sound table [.left 1 90] h136 n

theorem h137 : Packed.run table [.steps 33] z137 = some ⟨z138,0,33⟩ := by decide +kernel
theorem r137 (n : Nat) : run0 table (0*n+33) (z137.eval n) = some (z138.eval n) :=
  Packed.run_sound table [.steps 33] h137 n

theorem h138 : Packed.run table [.left 0 266] z138 = some ⟨z139,266,0⟩ := by decide +kernel
theorem r138 (n : Nat) : run0 table (266*n+0) (z138.eval n) = some (z139.eval n) :=
  Packed.run_sound table [.left 0 266] h138 n

theorem h139 : Packed.run table [.steps 64] z139 = some ⟨z140,0,64⟩ := by decide +kernel
theorem r139 (n : Nat) : run0 table (0*n+64) (z139.eval n) = some (z140.eval n) :=
  Packed.run_sound table [.steps 64] h139 n

theorem h140 : Packed.run table [.steps 64] z140 = some ⟨z141,0,64⟩ := by decide +kernel
theorem r140 (n : Nat) : run0 table (0*n+64) (z140.eval n) = some (z141.eval n) :=
  Packed.run_sound table [.steps 64] h140 n

theorem h141 : Packed.run table [.steps 64] z141 = some ⟨z142,0,64⟩ := by decide +kernel
theorem r141 (n : Nat) : run0 table (0*n+64) (z141.eval n) = some (z142.eval n) :=
  Packed.run_sound table [.steps 64] h141 n

theorem h142 : Packed.run table [.steps 57] z142 = some ⟨z143,0,57⟩ := by decide +kernel
theorem r142 (n : Nat) : run0 table (0*n+57) (z142.eval n) = some (z143.eval n) :=
  Packed.run_sound table [.steps 57] h142 n

theorem h143 : Packed.run table [.right 1 182] z143 = some ⟨z144,182,0⟩ := by decide +kernel
theorem r143 (n : Nat) : run0 table (182*n+0) (z143.eval n) = some (z144.eval n) :=
  Packed.run_sound table [.right 1 182] h143 n

theorem part128 (n : Nat) : run0 table (770*n+592) (z128.eval n) = some (z144.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r128 n) (r129 n)) (affineJoin (r130 n) (r131 n))) (affineJoin (affineJoin (r132 n) (r133 n)) (affineJoin (r134 n) (r135 n)))) (affineJoin (affineJoin (affineJoin (r136 n) (r137 n)) (affineJoin (r138 n) (r139 n))) (affineJoin (affineJoin (r140 n) (r141 n)) (affineJoin (r142 n) (r143 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

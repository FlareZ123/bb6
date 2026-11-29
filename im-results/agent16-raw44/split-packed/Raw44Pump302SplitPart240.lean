import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h240 : Packed.run table [.steps 64] z240 = some ⟨z241,0,64⟩ := by decide +kernel
theorem r240 (n : Nat) : run0 table (0*n+64) (z240.eval n) = some (z241.eval n) :=
  Packed.run_sound table [.steps 64] h240 n

theorem h241 : Packed.run table [.steps 64] z241 = some ⟨z242,0,64⟩ := by decide +kernel
theorem r241 (n : Nat) : run0 table (0*n+64) (z241.eval n) = some (z242.eval n) :=
  Packed.run_sound table [.steps 64] h241 n

theorem h242 : Packed.run table [.steps 58] z242 = some ⟨z243,0,58⟩ := by decide +kernel
theorem r242 (n : Nat) : run0 table (0*n+58) (z242.eval n) = some (z243.eval n) :=
  Packed.run_sound table [.steps 58] h242 n

theorem h243 : Packed.run table [.steps 48] z243 = some ⟨z244,0,48⟩ := by decide +kernel
theorem r243 (n : Nat) : run0 table (0*n+48) (z243.eval n) = some (z244.eval n) :=
  Packed.run_sound table [.steps 48] h243 n

theorem h244 : Packed.run table [.left 0 405] z244 = some ⟨z245,405,0⟩ := by decide +kernel
theorem r244 (n : Nat) : run0 table (405*n+0) (z244.eval n) = some (z245.eval n) :=
  Packed.run_sound table [.left 0 405] h244 n

theorem h245 : Packed.run table [.steps 64] z245 = some ⟨z246,0,64⟩ := by decide +kernel
theorem r245 (n : Nat) : run0 table (0*n+64) (z245.eval n) = some (z246.eval n) :=
  Packed.run_sound table [.steps 64] h245 n

theorem h246 : Packed.run table [.steps 64] z246 = some ⟨z247,0,64⟩ := by decide +kernel
theorem r246 (n : Nat) : run0 table (0*n+64) (z246.eval n) = some (z247.eval n) :=
  Packed.run_sound table [.steps 64] h246 n

theorem h247 : Packed.run table [.steps 35] z247 = some ⟨z248,0,35⟩ := by decide +kernel
theorem r247 (n : Nat) : run0 table (0*n+35) (z247.eval n) = some (z248.eval n) :=
  Packed.run_sound table [.steps 35] h247 n

theorem h248 : Packed.run table [.right 2 255] z248 = some ⟨z249,255,0⟩ := by decide +kernel
theorem r248 (n : Nat) : run0 table (255*n+0) (z248.eval n) = some (z249.eval n) :=
  Packed.run_sound table [.right 2 255] h248 n

theorem h249 : Packed.run table [.steps 64] z249 = some ⟨z250,0,64⟩ := by decide +kernel
theorem r249 (n : Nat) : run0 table (0*n+64) (z249.eval n) = some (z250.eval n) :=
  Packed.run_sound table [.steps 64] h249 n

theorem h250 : Packed.run table [.steps 64] z250 = some ⟨z251,0,64⟩ := by decide +kernel
theorem r250 (n : Nat) : run0 table (0*n+64) (z250.eval n) = some (z251.eval n) :=
  Packed.run_sound table [.steps 64] h250 n

theorem h251 : Packed.run table [.steps 64] z251 = some ⟨z252,0,64⟩ := by decide +kernel
theorem r251 (n : Nat) : run0 table (0*n+64) (z251.eval n) = some (z252.eval n) :=
  Packed.run_sound table [.steps 64] h251 n

theorem h252 : Packed.run table [.steps 58] z252 = some ⟨z253,0,58⟩ := by decide +kernel
theorem r252 (n : Nat) : run0 table (0*n+58) (z252.eval n) = some (z253.eval n) :=
  Packed.run_sound table [.steps 58] h252 n

theorem h253 : Packed.run table [.steps 51] z253 = some ⟨z254,0,51⟩ := by decide +kernel
theorem r253 (n : Nat) : run0 table (0*n+51) (z253.eval n) = some (z254.eval n) :=
  Packed.run_sound table [.steps 51] h253 n

theorem h254 : Packed.run table [.left 0 405] z254 = some ⟨z255,405,0⟩ := by decide +kernel
theorem r254 (n : Nat) : run0 table (405*n+0) (z254.eval n) = some (z255.eval n) :=
  Packed.run_sound table [.left 0 405] h254 n

theorem h255 : Packed.run table [.steps 64] z255 = some ⟨z256,0,64⟩ := by decide +kernel
theorem r255 (n : Nat) : run0 table (0*n+64) (z255.eval n) = some (z256.eval n) :=
  Packed.run_sound table [.steps 64] h255 n

theorem part240 (n : Nat) : run0 table (1065*n+762) (z240.eval n) = some (z256.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r240 n) (r241 n)) (affineJoin (r242 n) (r243 n))) (affineJoin (affineJoin (r244 n) (r245 n)) (affineJoin (r246 n) (r247 n)))) (affineJoin (affineJoin (affineJoin (r248 n) (r249 n)) (affineJoin (r250 n) (r251 n))) (affineJoin (affineJoin (r252 n) (r253 n)) (affineJoin (r254 n) (r255 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

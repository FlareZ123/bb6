import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h256 : Packed.run table [.steps 64] z256 = some ⟨z257,0,64⟩ := by decide +kernel
theorem r256 (n : Nat) : run0 table (0*n+64) (z256.eval n) = some (z257.eval n) :=
  Packed.run_sound table [.steps 64] h256 n

theorem h257 : Packed.run table [.steps 37] z257 = some ⟨z258,0,37⟩ := by decide +kernel
theorem r257 (n : Nat) : run0 table (0*n+37) (z257.eval n) = some (z258.eval n) :=
  Packed.run_sound table [.steps 37] h257 n

theorem h258 : Packed.run table [.right 1 255] z258 = some ⟨z259,255,0⟩ := by decide +kernel
theorem r258 (n : Nat) : run0 table (255*n+0) (z258.eval n) = some (z259.eval n) :=
  Packed.run_sound table [.right 1 255] h258 n

theorem h259 : Packed.run table [.steps 64] z259 = some ⟨z260,0,64⟩ := by decide +kernel
theorem r259 (n : Nat) : run0 table (0*n+64) (z259.eval n) = some (z260.eval n) :=
  Packed.run_sound table [.steps 64] h259 n

theorem h260 : Packed.run table [.steps 64] z260 = some ⟨z261,0,64⟩ := by decide +kernel
theorem r260 (n : Nat) : run0 table (0*n+64) (z260.eval n) = some (z261.eval n) :=
  Packed.run_sound table [.steps 64] h260 n

theorem h261 : Packed.run table [.steps 64] z261 = some ⟨z262,0,64⟩ := by decide +kernel
theorem r261 (n : Nat) : run0 table (0*n+64) (z261.eval n) = some (z262.eval n) :=
  Packed.run_sound table [.steps 64] h261 n

theorem h262 : Packed.run table [.steps 58] z262 = some ⟨z263,0,58⟩ := by decide +kernel
theorem r262 (n : Nat) : run0 table (0*n+58) (z262.eval n) = some (z263.eval n) :=
  Packed.run_sound table [.steps 58] h262 n

theorem h263 : Packed.run table [.steps 64] z263 = some ⟨z264,0,64⟩ := by decide +kernel
theorem r263 (n : Nat) : run0 table (0*n+64) (z263.eval n) = some (z264.eval n) :=
  Packed.run_sound table [.steps 64] h263 n

theorem h264 : Packed.run table [.steps 22] z264 = some ⟨z265,0,22⟩ := by decide +kernel
theorem r264 (n : Nat) : run0 table (0*n+22) (z264.eval n) = some (z265.eval n) :=
  Packed.run_sound table [.steps 22] h264 n

theorem h265 : Packed.run table [.left 0 405] z265 = some ⟨z266,405,0⟩ := by decide +kernel
theorem r265 (n : Nat) : run0 table (405*n+0) (z265.eval n) = some (z266.eval n) :=
  Packed.run_sound table [.left 0 405] h265 n

theorem h266 : Packed.run table [.steps 64] z266 = some ⟨z267,0,64⟩ := by decide +kernel
theorem r266 (n : Nat) : run0 table (0*n+64) (z266.eval n) = some (z267.eval n) :=
  Packed.run_sound table [.steps 64] h266 n

theorem h267 : Packed.run table [.steps 64] z267 = some ⟨z268,0,64⟩ := by decide +kernel
theorem r267 (n : Nat) : run0 table (0*n+64) (z267.eval n) = some (z268.eval n) :=
  Packed.run_sound table [.steps 64] h267 n

theorem h268 : Packed.run table [.steps 35] z268 = some ⟨z269,0,35⟩ := by decide +kernel
theorem r268 (n : Nat) : run0 table (0*n+35) (z268.eval n) = some (z269.eval n) :=
  Packed.run_sound table [.steps 35] h268 n

theorem h269 : Packed.run table [.right 2 255] z269 = some ⟨z270,255,0⟩ := by decide +kernel
theorem r269 (n : Nat) : run0 table (255*n+0) (z269.eval n) = some (z270.eval n) :=
  Packed.run_sound table [.right 2 255] h269 n

theorem h270 : Packed.run table [.steps 64] z270 = some ⟨z271,0,64⟩ := by decide +kernel
theorem r270 (n : Nat) : run0 table (0*n+64) (z270.eval n) = some (z271.eval n) :=
  Packed.run_sound table [.steps 64] h270 n

theorem h271 : Packed.run table [.steps 64] z271 = some ⟨z272,0,64⟩ := by decide +kernel
theorem r271 (n : Nat) : run0 table (0*n+64) (z271.eval n) = some (z272.eval n) :=
  Packed.run_sound table [.steps 64] h271 n

theorem part256 (n : Nat) : run0 table (915*n+728) (z256.eval n) = some (z272.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r256 n) (r257 n)) (affineJoin (r258 n) (r259 n))) (affineJoin (affineJoin (r260 n) (r261 n)) (affineJoin (r262 n) (r263 n)))) (affineJoin (affineJoin (affineJoin (r264 n) (r265 n)) (affineJoin (r266 n) (r267 n))) (affineJoin (affineJoin (r268 n) (r269 n)) (affineJoin (r270 n) (r271 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

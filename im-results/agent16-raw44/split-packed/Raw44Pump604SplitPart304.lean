import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h304 : Packed.run table [.steps 64] z304 = some ⟨z305,0,64⟩ := by decide +kernel
theorem r304 (n : Nat) : run0 table (0*n+64) (z304.eval n) = some (z305.eval n) :=
  Packed.run_sound table [.steps 64] h304 n

theorem h305 : Packed.run table [.steps 58] z305 = some ⟨z306,0,58⟩ := by decide +kernel
theorem r305 (n : Nat) : run0 table (0*n+58) (z305.eval n) = some (z306.eval n) :=
  Packed.run_sound table [.steps 58] h305 n

theorem h306 : Packed.run table [.steps 64] z306 = some ⟨z307,0,64⟩ := by decide +kernel
theorem r306 (n : Nat) : run0 table (0*n+64) (z306.eval n) = some (z307.eval n) :=
  Packed.run_sound table [.steps 64] h306 n

theorem h307 : Packed.run table [.steps 64] z307 = some ⟨z308,0,64⟩ := by decide +kernel
theorem r307 (n : Nat) : run0 table (0*n+64) (z307.eval n) = some (z308.eval n) :=
  Packed.run_sound table [.steps 64] h307 n

theorem h308 : Packed.run table [.steps 64] z308 = some ⟨z309,0,64⟩ := by decide +kernel
theorem r308 (n : Nat) : run0 table (0*n+64) (z308.eval n) = some (z309.eval n) :=
  Packed.run_sound table [.steps 64] h308 n

theorem h309 : Packed.run table [.steps 58] z309 = some ⟨z310,0,58⟩ := by decide +kernel
theorem r309 (n : Nat) : run0 table (0*n+58) (z309.eval n) = some (z310.eval n) :=
  Packed.run_sound table [.steps 58] h309 n

theorem h310 : Packed.run table [.steps 64] z310 = some ⟨z311,0,64⟩ := by decide +kernel
theorem r310 (n : Nat) : run0 table (0*n+64) (z310.eval n) = some (z311.eval n) :=
  Packed.run_sound table [.steps 64] h310 n

theorem h311 : Packed.run table [.steps 64] z311 = some ⟨z312,0,64⟩ := by decide +kernel
theorem r311 (n : Nat) : run0 table (0*n+64) (z311.eval n) = some (z312.eval n) :=
  Packed.run_sound table [.steps 64] h311 n

theorem h312 : Packed.run table [.steps 64] z312 = some ⟨z313,0,64⟩ := by decide +kernel
theorem r312 (n : Nat) : run0 table (0*n+64) (z312.eval n) = some (z313.eval n) :=
  Packed.run_sound table [.steps 64] h312 n

theorem h313 : Packed.run table [.steps 58] z313 = some ⟨z314,0,58⟩ := by decide +kernel
theorem r313 (n : Nat) : run0 table (0*n+58) (z313.eval n) = some (z314.eval n) :=
  Packed.run_sound table [.steps 58] h313 n

theorem h314 : Packed.run table [.steps 61] z314 = some ⟨z315,0,61⟩ := by decide +kernel
theorem r314 (n : Nat) : run0 table (0*n+61) (z314.eval n) = some (z315.eval n) :=
  Packed.run_sound table [.steps 61] h314 n

theorem h315 : Packed.run table [.right 1 182] z315 = some ⟨z316,182,0⟩ := by decide +kernel
theorem r315 (n : Nat) : run0 table (182*n+0) (z315.eval n) = some (z316.eval n) :=
  Packed.run_sound table [.right 1 182] h315 n

theorem h316 : Packed.run table [.steps 23] z316 = some ⟨z317,0,23⟩ := by decide +kernel
theorem r316 (n : Nat) : run0 table (0*n+23) (z316.eval n) = some (z317.eval n) :=
  Packed.run_sound table [.steps 23] h316 n

theorem h317 : Packed.run table [.right 1 50] z317 = some ⟨z318,50,0⟩ := by decide +kernel
theorem r317 (n : Nat) : run0 table (50*n+0) (z317.eval n) = some (z318.eval n) :=
  Packed.run_sound table [.right 1 50] h317 n

theorem h318 : Packed.run table [.steps 64] z318 = some ⟨z319,0,64⟩ := by decide +kernel
theorem r318 (n : Nat) : run0 table (0*n+64) (z318.eval n) = some (z319.eval n) :=
  Packed.run_sound table [.steps 64] h318 n

theorem h319 : Packed.run table [.steps 10] z319 = some ⟨z320,0,10⟩ := by decide +kernel
theorem r319 (n : Nat) : run0 table (0*n+10) (z319.eval n) = some (z320.eval n) :=
  Packed.run_sound table [.steps 10] h319 n

theorem part304 (n : Nat) : run0 table (232*n+780) (z304.eval n) = some (z320.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r304 n) (r305 n)) (affineJoin (r306 n) (r307 n))) (affineJoin (affineJoin (r308 n) (r309 n)) (affineJoin (r310 n) (r311 n)))) (affineJoin (affineJoin (affineJoin (r312 n) (r313 n)) (affineJoin (r314 n) (r315 n))) (affineJoin (affineJoin (r316 n) (r317 n)) (affineJoin (r318 n) (r319 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

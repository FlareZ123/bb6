import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h320 : Packed.run table [.left 1 90] z320 = some ⟨z321,90,0⟩ := by decide +kernel
theorem r320 (n : Nat) : run0 table (90*n+0) (z320.eval n) = some (z321.eval n) :=
  Packed.run_sound table [.left 1 90] h320 n

theorem h321 : Packed.run table [.steps 33] z321 = some ⟨z322,0,33⟩ := by decide +kernel
theorem r321 (n : Nat) : run0 table (0*n+33) (z321.eval n) = some (z322.eval n) :=
  Packed.run_sound table [.steps 33] h321 n

theorem h322 : Packed.run table [.left 0 266] z322 = some ⟨z323,266,0⟩ := by decide +kernel
theorem r322 (n : Nat) : run0 table (266*n+0) (z322.eval n) = some (z323.eval n) :=
  Packed.run_sound table [.left 0 266] h322 n

theorem h323 : Packed.run table [.steps 64] z323 = some ⟨z324,0,64⟩ := by decide +kernel
theorem r323 (n : Nat) : run0 table (0*n+64) (z323.eval n) = some (z324.eval n) :=
  Packed.run_sound table [.steps 64] h323 n

theorem h324 : Packed.run table [.steps 64] z324 = some ⟨z325,0,64⟩ := by decide +kernel
theorem r324 (n : Nat) : run0 table (0*n+64) (z324.eval n) = some (z325.eval n) :=
  Packed.run_sound table [.steps 64] h324 n

theorem h325 : Packed.run table [.steps 64] z325 = some ⟨z326,0,64⟩ := by decide +kernel
theorem r325 (n : Nat) : run0 table (0*n+64) (z325.eval n) = some (z326.eval n) :=
  Packed.run_sound table [.steps 64] h325 n

theorem h326 : Packed.run table [.steps 58] z326 = some ⟨z327,0,58⟩ := by decide +kernel
theorem r326 (n : Nat) : run0 table (0*n+58) (z326.eval n) = some (z327.eval n) :=
  Packed.run_sound table [.steps 58] h326 n

theorem h327 : Packed.run table [.steps 23] z327 = some ⟨z328,0,23⟩ := by decide +kernel
theorem r327 (n : Nat) : run0 table (0*n+23) (z327.eval n) = some (z328.eval n) :=
  Packed.run_sound table [.steps 23] h327 n

theorem h328 : Packed.run table [.right 1 182] z328 = some ⟨z329,182,0⟩ := by decide +kernel
theorem r328 (n : Nat) : run0 table (182*n+0) (z328.eval n) = some (z329.eval n) :=
  Packed.run_sound table [.right 1 182] h328 n

theorem h329 : Packed.run table [.steps 23] z329 = some ⟨z330,0,23⟩ := by decide +kernel
theorem r329 (n : Nat) : run0 table (0*n+23) (z329.eval n) = some (z330.eval n) :=
  Packed.run_sound table [.steps 23] h329 n

theorem h330 : Packed.run table [.right 1 50] z330 = some ⟨z331,50,0⟩ := by decide +kernel
theorem r330 (n : Nat) : run0 table (50*n+0) (z330.eval n) = some (z331.eval n) :=
  Packed.run_sound table [.right 1 50] h330 n

theorem h331 : Packed.run table [.steps 64] z331 = some ⟨z332,0,64⟩ := by decide +kernel
theorem r331 (n : Nat) : run0 table (0*n+64) (z331.eval n) = some (z332.eval n) :=
  Packed.run_sound table [.steps 64] h331 n

theorem h332 : Packed.run table [.steps 10] z332 = some ⟨z333,0,10⟩ := by decide +kernel
theorem r332 (n : Nat) : run0 table (0*n+10) (z332.eval n) = some (z333.eval n) :=
  Packed.run_sound table [.steps 10] h332 n

theorem h333 : Packed.run table [.left 1 90] z333 = some ⟨z334,90,0⟩ := by decide +kernel
theorem r333 (n : Nat) : run0 table (90*n+0) (z333.eval n) = some (z334.eval n) :=
  Packed.run_sound table [.left 1 90] h333 n

theorem h334 : Packed.run table [.steps 33] z334 = some ⟨z335,0,33⟩ := by decide +kernel
theorem r334 (n : Nat) : run0 table (0*n+33) (z334.eval n) = some (z335.eval n) :=
  Packed.run_sound table [.steps 33] h334 n

theorem h335 : Packed.run table [.left 0 266] z335 = some ⟨z336,266,0⟩ := by decide +kernel
theorem r335 (n : Nat) : run0 table (266*n+0) (z335.eval n) = some (z336.eval n) :=
  Packed.run_sound table [.left 0 266] h335 n

theorem part320 (n : Nat) : run0 table (944*n+436) (z320.eval n) = some (z336.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r320 n) (r321 n)) (affineJoin (r322 n) (r323 n))) (affineJoin (affineJoin (r324 n) (r325 n)) (affineJoin (r326 n) (r327 n)))) (affineJoin (affineJoin (affineJoin (r328 n) (r329 n)) (affineJoin (r330 n) (r331 n))) (affineJoin (affineJoin (r332 n) (r333 n)) (affineJoin (r334 n) (r335 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

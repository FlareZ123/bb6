import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h528 : Packed.run table [.steps 64] z528 = some ⟨z529,0,64⟩ := by decide +kernel
theorem r528 (n : Nat) : run0 table (0*n+64) (z528.eval n) = some (z529.eval n) :=
  Packed.run_sound table [.steps 64] h528 n

theorem h529 : Packed.run table [.steps 64] z529 = some ⟨z530,0,64⟩ := by decide +kernel
theorem r529 (n : Nat) : run0 table (0*n+64) (z529.eval n) = some (z530.eval n) :=
  Packed.run_sound table [.steps 64] h529 n

theorem h530 : Packed.run table [.steps 64] z530 = some ⟨z531,0,64⟩ := by decide +kernel
theorem r530 (n : Nat) : run0 table (0*n+64) (z530.eval n) = some (z531.eval n) :=
  Packed.run_sound table [.steps 64] h530 n

theorem h531 : Packed.run table [.steps 17] z531 = some ⟨z532,0,17⟩ := by decide +kernel
theorem r531 (n : Nat) : run0 table (0*n+17) (z531.eval n) = some (z532.eval n) :=
  Packed.run_sound table [.steps 17] h531 n

theorem h532 : Packed.run table [.right 1 182] z532 = some ⟨z533,182,0⟩ := by decide +kernel
theorem r532 (n : Nat) : run0 table (182*n+0) (z532.eval n) = some (z533.eval n) :=
  Packed.run_sound table [.right 1 182] h532 n

theorem h533 : Packed.run table [.steps 23] z533 = some ⟨z534,0,23⟩ := by decide +kernel
theorem r533 (n : Nat) : run0 table (0*n+23) (z533.eval n) = some (z534.eval n) :=
  Packed.run_sound table [.steps 23] h533 n

theorem h534 : Packed.run table [.right 1 50] z534 = some ⟨z535,50,0⟩ := by decide +kernel
theorem r534 (n : Nat) : run0 table (50*n+0) (z534.eval n) = some (z535.eval n) :=
  Packed.run_sound table [.right 1 50] h534 n

theorem h535 : Packed.run table [.steps 64] z535 = some ⟨z536,0,64⟩ := by decide +kernel
theorem r535 (n : Nat) : run0 table (0*n+64) (z535.eval n) = some (z536.eval n) :=
  Packed.run_sound table [.steps 64] h535 n

theorem h536 : Packed.run table [.steps 38] z536 = some ⟨z537,0,38⟩ := by decide +kernel
theorem r536 (n : Nat) : run0 table (0*n+38) (z536.eval n) = some (z537.eval n) :=
  Packed.run_sound table [.steps 38] h536 n

theorem h537 : Packed.run table [.left 1 90] z537 = some ⟨z538,90,0⟩ := by decide +kernel
theorem r537 (n : Nat) : run0 table (90*n+0) (z537.eval n) = some (z538.eval n) :=
  Packed.run_sound table [.left 1 90] h537 n

theorem h538 : Packed.run table [.steps 33] z538 = some ⟨z539,0,33⟩ := by decide +kernel
theorem r538 (n : Nat) : run0 table (0*n+33) (z538.eval n) = some (z539.eval n) :=
  Packed.run_sound table [.steps 33] h538 n

theorem h539 : Packed.run table [.left 0 266] z539 = some ⟨z540,266,0⟩ := by decide +kernel
theorem r539 (n : Nat) : run0 table (266*n+0) (z539.eval n) = some (z540.eval n) :=
  Packed.run_sound table [.left 0 266] h539 n

theorem h540 : Packed.run table [.steps 64] z540 = some ⟨z541,0,64⟩ := by decide +kernel
theorem r540 (n : Nat) : run0 table (0*n+64) (z540.eval n) = some (z541.eval n) :=
  Packed.run_sound table [.steps 64] h540 n

theorem h541 : Packed.run table [.steps 64] z541 = some ⟨z542,0,64⟩ := by decide +kernel
theorem r541 (n : Nat) : run0 table (0*n+64) (z541.eval n) = some (z542.eval n) :=
  Packed.run_sound table [.steps 64] h541 n

theorem h542 : Packed.run table [.steps 64] z542 = some ⟨z543,0,64⟩ := by decide +kernel
theorem r542 (n : Nat) : run0 table (0*n+64) (z542.eval n) = some (z543.eval n) :=
  Packed.run_sound table [.steps 64] h542 n

theorem h543 : Packed.run table [.steps 58] z543 = some ⟨z544,0,58⟩ := by decide +kernel
theorem r543 (n : Nat) : run0 table (0*n+58) (z543.eval n) = some (z544.eval n) :=
  Packed.run_sound table [.steps 58] h543 n

theorem part528 (n : Nat) : run0 table (588*n+617) (z528.eval n) = some (z544.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r528 n) (r529 n)) (affineJoin (r530 n) (r531 n))) (affineJoin (affineJoin (r532 n) (r533 n)) (affineJoin (r534 n) (r535 n)))) (affineJoin (affineJoin (affineJoin (r536 n) (r537 n)) (affineJoin (r538 n) (r539 n))) (affineJoin (affineJoin (r540 n) (r541 n)) (affineJoin (r542 n) (r543 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

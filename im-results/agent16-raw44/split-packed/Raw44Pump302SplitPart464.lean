import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h464 : Packed.run table [.steps 64] z464 = some ⟨z465,0,64⟩ := by decide +kernel
theorem r464 (n : Nat) : run0 table (0*n+64) (z464.eval n) = some (z465.eval n) :=
  Packed.run_sound table [.steps 64] h464 n

theorem h465 : Packed.run table [.steps 64] z465 = some ⟨z466,0,64⟩ := by decide +kernel
theorem r465 (n : Nat) : run0 table (0*n+64) (z465.eval n) = some (z466.eval n) :=
  Packed.run_sound table [.steps 64] h465 n

theorem h466 : Packed.run table [.steps 51] z466 = some ⟨z467,0,51⟩ := by decide +kernel
theorem r466 (n : Nat) : run0 table (0*n+51) (z466.eval n) = some (z467.eval n) :=
  Packed.run_sound table [.steps 51] h466 n

theorem h467 : Packed.run table [.left 0 405] z467 = some ⟨z468,405,0⟩ := by decide +kernel
theorem r467 (n : Nat) : run0 table (405*n+0) (z467.eval n) = some (z468.eval n) :=
  Packed.run_sound table [.left 0 405] h467 n

theorem h468 : Packed.run table [.steps 64] z468 = some ⟨z469,0,64⟩ := by decide +kernel
theorem r468 (n : Nat) : run0 table (0*n+64) (z468.eval n) = some (z469.eval n) :=
  Packed.run_sound table [.steps 64] h468 n

theorem h469 : Packed.run table [.steps 64] z469 = some ⟨z470,0,64⟩ := by decide +kernel
theorem r469 (n : Nat) : run0 table (0*n+64) (z469.eval n) = some (z470.eval n) :=
  Packed.run_sound table [.steps 64] h469 n

theorem h470 : Packed.run table [.steps 37] z470 = some ⟨z471,0,37⟩ := by decide +kernel
theorem r470 (n : Nat) : run0 table (0*n+37) (z470.eval n) = some (z471.eval n) :=
  Packed.run_sound table [.steps 37] h470 n

theorem h471 : Packed.run table [.right 1 255] z471 = some ⟨z472,255,0⟩ := by decide +kernel
theorem r471 (n : Nat) : run0 table (255*n+0) (z471.eval n) = some (z472.eval n) :=
  Packed.run_sound table [.right 1 255] h471 n

theorem h472 : Packed.run table [.steps 64] z472 = some ⟨z473,0,64⟩ := by decide +kernel
theorem r472 (n : Nat) : run0 table (0*n+64) (z472.eval n) = some (z473.eval n) :=
  Packed.run_sound table [.steps 64] h472 n

theorem h473 : Packed.run table [.steps 64] z473 = some ⟨z474,0,64⟩ := by decide +kernel
theorem r473 (n : Nat) : run0 table (0*n+64) (z473.eval n) = some (z474.eval n) :=
  Packed.run_sound table [.steps 64] h473 n

theorem h474 : Packed.run table [.steps 64] z474 = some ⟨z475,0,64⟩ := by decide +kernel
theorem r474 (n : Nat) : run0 table (0*n+64) (z474.eval n) = some (z475.eval n) :=
  Packed.run_sound table [.steps 64] h474 n

theorem h475 : Packed.run table [.steps 58] z475 = some ⟨z476,0,58⟩ := by decide +kernel
theorem r475 (n : Nat) : run0 table (0*n+58) (z475.eval n) = some (z476.eval n) :=
  Packed.run_sound table [.steps 58] h475 n

theorem h476 : Packed.run table [.steps 64] z476 = some ⟨z477,0,64⟩ := by decide +kernel
theorem r476 (n : Nat) : run0 table (0*n+64) (z476.eval n) = some (z477.eval n) :=
  Packed.run_sound table [.steps 64] h476 n

theorem h477 : Packed.run table [.steps 64] z477 = some ⟨z478,0,64⟩ := by decide +kernel
theorem r477 (n : Nat) : run0 table (0*n+64) (z477.eval n) = some (z478.eval n) :=
  Packed.run_sound table [.steps 64] h477 n

theorem h478 : Packed.run table [.steps 60] z478 = some ⟨z479,0,60⟩ := by decide +kernel
theorem r478 (n : Nat) : run0 table (0*n+60) (z478.eval n) = some (z479.eval n) :=
  Packed.run_sound table [.steps 60] h478 n

theorem h479 : Packed.run table [.left 0 405] z479 = some ⟨z480,405,0⟩ := by decide +kernel
theorem r479 (n : Nat) : run0 table (405*n+0) (z479.eval n) = some (z480.eval n) :=
  Packed.run_sound table [.left 0 405] h479 n

theorem part464 (n : Nat) : run0 table (1065*n+782) (z464.eval n) = some (z480.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r464 n) (r465 n)) (affineJoin (r466 n) (r467 n))) (affineJoin (affineJoin (r468 n) (r469 n)) (affineJoin (r470 n) (r471 n)))) (affineJoin (affineJoin (affineJoin (r472 n) (r473 n)) (affineJoin (r474 n) (r475 n))) (affineJoin (affineJoin (r476 n) (r477 n)) (affineJoin (r478 n) (r479 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

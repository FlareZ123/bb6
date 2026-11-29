import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h624 : Packed.run table [.steps 64] z624 = some ⟨z625,0,64⟩ := by decide +kernel
theorem r624 (n : Nat) : run0 table (0*n+64) (z624.eval n) = some (z625.eval n) :=
  Packed.run_sound table [.steps 64] h624 n

theorem h625 : Packed.run table [.steps 64] z625 = some ⟨z626,0,64⟩ := by decide +kernel
theorem r625 (n : Nat) : run0 table (0*n+64) (z625.eval n) = some (z626.eval n) :=
  Packed.run_sound table [.steps 64] h625 n

theorem h626 : Packed.run table [.steps 58] z626 = some ⟨z627,0,58⟩ := by decide +kernel
theorem r626 (n : Nat) : run0 table (0*n+58) (z626.eval n) = some (z627.eval n) :=
  Packed.run_sound table [.steps 58] h626 n

theorem h627 : Packed.run table [.steps 64] z627 = some ⟨z628,0,64⟩ := by decide +kernel
theorem r627 (n : Nat) : run0 table (0*n+64) (z627.eval n) = some (z628.eval n) :=
  Packed.run_sound table [.steps 64] h627 n

theorem h628 : Packed.run table [.steps 64] z628 = some ⟨z629,0,64⟩ := by decide +kernel
theorem r628 (n : Nat) : run0 table (0*n+64) (z628.eval n) = some (z629.eval n) :=
  Packed.run_sound table [.steps 64] h628 n

theorem h629 : Packed.run table [.steps 64] z629 = some ⟨z630,0,64⟩ := by decide +kernel
theorem r629 (n : Nat) : run0 table (0*n+64) (z629.eval n) = some (z630.eval n) :=
  Packed.run_sound table [.steps 64] h629 n

theorem h630 : Packed.run table [.steps 58] z630 = some ⟨z631,0,58⟩ := by decide +kernel
theorem r630 (n : Nat) : run0 table (0*n+58) (z630.eval n) = some (z631.eval n) :=
  Packed.run_sound table [.steps 58] h630 n

theorem h631 : Packed.run table [.steps 21] z631 = some ⟨z632,0,21⟩ := by decide +kernel
theorem r631 (n : Nat) : run0 table (0*n+21) (z631.eval n) = some (z632.eval n) :=
  Packed.run_sound table [.steps 21] h631 n

theorem h632 : Packed.run table [.left 0 405] z632 = some ⟨z633,405,0⟩ := by decide +kernel
theorem r632 (n : Nat) : run0 table (405*n+0) (z632.eval n) = some (z633.eval n) :=
  Packed.run_sound table [.left 0 405] h632 n

theorem h633 : Packed.run table [.steps 64] z633 = some ⟨z634,0,64⟩ := by decide +kernel
theorem r633 (n : Nat) : run0 table (0*n+64) (z633.eval n) = some (z634.eval n) :=
  Packed.run_sound table [.steps 64] h633 n

theorem h634 : Packed.run table [.steps 64] z634 = some ⟨z635,0,64⟩ := by decide +kernel
theorem r634 (n : Nat) : run0 table (0*n+64) (z634.eval n) = some (z635.eval n) :=
  Packed.run_sound table [.steps 64] h634 n

theorem h635 : Packed.run table [.steps 37] z635 = some ⟨z636,0,37⟩ := by decide +kernel
theorem r635 (n : Nat) : run0 table (0*n+37) (z635.eval n) = some (z636.eval n) :=
  Packed.run_sound table [.steps 37] h635 n

theorem h636 : Packed.run table [.right 1 255] z636 = some ⟨z637,255,0⟩ := by decide +kernel
theorem r636 (n : Nat) : run0 table (255*n+0) (z636.eval n) = some (z637.eval n) :=
  Packed.run_sound table [.right 1 255] h636 n

theorem h637 : Packed.run table [.steps 64] z637 = some ⟨z638,0,64⟩ := by decide +kernel
theorem r637 (n : Nat) : run0 table (0*n+64) (z637.eval n) = some (z638.eval n) :=
  Packed.run_sound table [.steps 64] h637 n

theorem h638 : Packed.run table [.steps 64] z638 = some ⟨z639,0,64⟩ := by decide +kernel
theorem r638 (n : Nat) : run0 table (0*n+64) (z638.eval n) = some (z639.eval n) :=
  Packed.run_sound table [.steps 64] h638 n

theorem h639 : Packed.run table [.steps 64] z639 = some ⟨z640,0,64⟩ := by decide +kernel
theorem r639 (n : Nat) : run0 table (0*n+64) (z639.eval n) = some (z640.eval n) :=
  Packed.run_sound table [.steps 64] h639 n

theorem part624 (n : Nat) : run0 table (660*n+814) (z624.eval n) = some (z640.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r624 n) (r625 n)) (affineJoin (r626 n) (r627 n))) (affineJoin (affineJoin (r628 n) (r629 n)) (affineJoin (r630 n) (r631 n)))) (affineJoin (affineJoin (affineJoin (r632 n) (r633 n)) (affineJoin (r634 n) (r635 n))) (affineJoin (affineJoin (r636 n) (r637 n)) (affineJoin (r638 n) (r639 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

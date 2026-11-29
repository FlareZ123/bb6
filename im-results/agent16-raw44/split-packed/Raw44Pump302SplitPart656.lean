import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h656 : Packed.run table [.steps 64] z656 = some ⟨z657,0,64⟩ := by decide +kernel
theorem r656 (n : Nat) : run0 table (0*n+64) (z656.eval n) = some (z657.eval n) :=
  Packed.run_sound table [.steps 64] h656 n

theorem h657 : Packed.run table [.steps 64] z657 = some ⟨z658,0,64⟩ := by decide +kernel
theorem r657 (n : Nat) : run0 table (0*n+64) (z657.eval n) = some (z658.eval n) :=
  Packed.run_sound table [.steps 64] h657 n

theorem h658 : Packed.run table [.steps 64] z658 = some ⟨z659,0,64⟩ := by decide +kernel
theorem r658 (n : Nat) : run0 table (0*n+64) (z658.eval n) = some (z659.eval n) :=
  Packed.run_sound table [.steps 64] h658 n

theorem h659 : Packed.run table [.steps 58] z659 = some ⟨z660,0,58⟩ := by decide +kernel
theorem r659 (n : Nat) : run0 table (0*n+58) (z659.eval n) = some (z660.eval n) :=
  Packed.run_sound table [.steps 58] h659 n

theorem h660 : Packed.run table [.steps 64] z660 = some ⟨z661,0,64⟩ := by decide +kernel
theorem r660 (n : Nat) : run0 table (0*n+64) (z660.eval n) = some (z661.eval n) :=
  Packed.run_sound table [.steps 64] h660 n

theorem h661 : Packed.run table [.steps 15] z661 = some ⟨z662,0,15⟩ := by decide +kernel
theorem r661 (n : Nat) : run0 table (0*n+15) (z661.eval n) = some (z662.eval n) :=
  Packed.run_sound table [.steps 15] h661 n

theorem h662 : Packed.run table [.left 0 405] z662 = some ⟨z663,405,0⟩ := by decide +kernel
theorem r662 (n : Nat) : run0 table (405*n+0) (z662.eval n) = some (z663.eval n) :=
  Packed.run_sound table [.left 0 405] h662 n

theorem h663 : Packed.run table [.steps 64] z663 = some ⟨z664,0,64⟩ := by decide +kernel
theorem r663 (n : Nat) : run0 table (0*n+64) (z663.eval n) = some (z664.eval n) :=
  Packed.run_sound table [.steps 64] h663 n

theorem h664 : Packed.run table [.steps 64] z664 = some ⟨z665,0,64⟩ := by decide +kernel
theorem r664 (n : Nat) : run0 table (0*n+64) (z664.eval n) = some (z665.eval n) :=
  Packed.run_sound table [.steps 64] h664 n

theorem h665 : Packed.run table [.steps 37] z665 = some ⟨z666,0,37⟩ := by decide +kernel
theorem r665 (n : Nat) : run0 table (0*n+37) (z665.eval n) = some (z666.eval n) :=
  Packed.run_sound table [.steps 37] h665 n

theorem h666 : Packed.run table [.right 1 255] z666 = some ⟨z667,255,0⟩ := by decide +kernel
theorem r666 (n : Nat) : run0 table (255*n+0) (z666.eval n) = some (z667.eval n) :=
  Packed.run_sound table [.right 1 255] h666 n

theorem h667 : Packed.run table [.steps 64] z667 = some ⟨z668,0,64⟩ := by decide +kernel
theorem r667 (n : Nat) : run0 table (0*n+64) (z667.eval n) = some (z668.eval n) :=
  Packed.run_sound table [.steps 64] h667 n

theorem h668 : Packed.run table [.steps 64] z668 = some ⟨z669,0,64⟩ := by decide +kernel
theorem r668 (n : Nat) : run0 table (0*n+64) (z668.eval n) = some (z669.eval n) :=
  Packed.run_sound table [.steps 64] h668 n

theorem h669 : Packed.run table [.steps 64] z669 = some ⟨z670,0,64⟩ := by decide +kernel
theorem r669 (n : Nat) : run0 table (0*n+64) (z669.eval n) = some (z670.eval n) :=
  Packed.run_sound table [.steps 64] h669 n

theorem h670 : Packed.run table [.steps 58] z670 = some ⟨z671,0,58⟩ := by decide +kernel
theorem r670 (n : Nat) : run0 table (0*n+58) (z670.eval n) = some (z671.eval n) :=
  Packed.run_sound table [.steps 58] h670 n

theorem h671 : Packed.run table [.steps 64] z671 = some ⟨z672,0,64⟩ := by decide +kernel
theorem r671 (n : Nat) : run0 table (0*n+64) (z671.eval n) = some (z672.eval n) :=
  Packed.run_sound table [.steps 64] h671 n

theorem part656 (n : Nat) : run0 table (660*n+808) (z656.eval n) = some (z672.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r656 n) (r657 n)) (affineJoin (r658 n) (r659 n))) (affineJoin (affineJoin (r660 n) (r661 n)) (affineJoin (r662 n) (r663 n)))) (affineJoin (affineJoin (affineJoin (r664 n) (r665 n)) (affineJoin (r666 n) (r667 n))) (affineJoin (affineJoin (r668 n) (r669 n)) (affineJoin (r670 n) (r671 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

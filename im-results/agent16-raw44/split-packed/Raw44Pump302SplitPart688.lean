import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h688 : Packed.run table [.steps 64] z688 = some ⟨z689,0,64⟩ := by decide +kernel
theorem r688 (n : Nat) : run0 table (0*n+64) (z688.eval n) = some (z689.eval n) :=
  Packed.run_sound table [.steps 64] h688 n

theorem h689 : Packed.run table [.steps 58] z689 = some ⟨z690,0,58⟩ := by decide +kernel
theorem r689 (n : Nat) : run0 table (0*n+58) (z689.eval n) = some (z690.eval n) :=
  Packed.run_sound table [.steps 58] h689 n

theorem h690 : Packed.run table [.steps 64] z690 = some ⟨z691,0,64⟩ := by decide +kernel
theorem r690 (n : Nat) : run0 table (0*n+64) (z690.eval n) = some (z691.eval n) :=
  Packed.run_sound table [.steps 64] h690 n

theorem h691 : Packed.run table [.steps 41] z691 = some ⟨z692,0,41⟩ := by decide +kernel
theorem r691 (n : Nat) : run0 table (0*n+41) (z691.eval n) = some (z692.eval n) :=
  Packed.run_sound table [.steps 41] h691 n

theorem h692 : Packed.run table [.left 0 405] z692 = some ⟨z693,405,0⟩ := by decide +kernel
theorem r692 (n : Nat) : run0 table (405*n+0) (z692.eval n) = some (z693.eval n) :=
  Packed.run_sound table [.left 0 405] h692 n

theorem h693 : Packed.run table [.steps 64] z693 = some ⟨z694,0,64⟩ := by decide +kernel
theorem r693 (n : Nat) : run0 table (0*n+64) (z693.eval n) = some (z694.eval n) :=
  Packed.run_sound table [.steps 64] h693 n

theorem h694 : Packed.run table [.steps 64] z694 = some ⟨z695,0,64⟩ := by decide +kernel
theorem r694 (n : Nat) : run0 table (0*n+64) (z694.eval n) = some (z695.eval n) :=
  Packed.run_sound table [.steps 64] h694 n

theorem h695 : Packed.run table [.steps 37] z695 = some ⟨z696,0,37⟩ := by decide +kernel
theorem r695 (n : Nat) : run0 table (0*n+37) (z695.eval n) = some (z696.eval n) :=
  Packed.run_sound table [.steps 37] h695 n

theorem h696 : Packed.run table [.right 1 255] z696 = some ⟨z697,255,0⟩ := by decide +kernel
theorem r696 (n : Nat) : run0 table (255*n+0) (z696.eval n) = some (z697.eval n) :=
  Packed.run_sound table [.right 1 255] h696 n

theorem h697 : Packed.run table [.steps 64] z697 = some ⟨z698,0,64⟩ := by decide +kernel
theorem r697 (n : Nat) : run0 table (0*n+64) (z697.eval n) = some (z698.eval n) :=
  Packed.run_sound table [.steps 64] h697 n

theorem h698 : Packed.run table [.steps 64] z698 = some ⟨z699,0,64⟩ := by decide +kernel
theorem r698 (n : Nat) : run0 table (0*n+64) (z698.eval n) = some (z699.eval n) :=
  Packed.run_sound table [.steps 64] h698 n

theorem h699 : Packed.run table [.steps 64] z699 = some ⟨z700,0,64⟩ := by decide +kernel
theorem r699 (n : Nat) : run0 table (0*n+64) (z699.eval n) = some (z700.eval n) :=
  Packed.run_sound table [.steps 64] h699 n

theorem h700 : Packed.run table [.steps 58] z700 = some ⟨z701,0,58⟩ := by decide +kernel
theorem r700 (n : Nat) : run0 table (0*n+58) (z700.eval n) = some (z701.eval n) :=
  Packed.run_sound table [.steps 58] h700 n

theorem h701 : Packed.run table [.steps 64] z701 = some ⟨z702,0,64⟩ := by decide +kernel
theorem r701 (n : Nat) : run0 table (0*n+64) (z701.eval n) = some (z702.eval n) :=
  Packed.run_sound table [.steps 64] h701 n

theorem h702 : Packed.run table [.steps 64] z702 = some ⟨z703,0,64⟩ := by decide +kernel
theorem r702 (n : Nat) : run0 table (0*n+64) (z702.eval n) = some (z703.eval n) :=
  Packed.run_sound table [.steps 64] h702 n

theorem h703 : Packed.run table [.steps 64] z703 = some ⟨z704,0,64⟩ := by decide +kernel
theorem r703 (n : Nat) : run0 table (0*n+64) (z703.eval n) = some (z704.eval n) :=
  Packed.run_sound table [.steps 64] h703 n

theorem part688 (n : Nat) : run0 table (660*n+834) (z688.eval n) = some (z704.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r688 n) (r689 n)) (affineJoin (r690 n) (r691 n))) (affineJoin (affineJoin (r692 n) (r693 n)) (affineJoin (r694 n) (r695 n)))) (affineJoin (affineJoin (affineJoin (r696 n) (r697 n)) (affineJoin (r698 n) (r699 n))) (affineJoin (affineJoin (r700 n) (r701 n)) (affineJoin (r702 n) (r703 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

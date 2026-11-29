import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h752 : Packed.run table [.steps 63] z752 = some ⟨z753,0,63⟩ := by decide +kernel
theorem r752 (n : Nat) : run0 table (0*n+63) (z752.eval n) = some (z753.eval n) :=
  Packed.run_sound table [.steps 63] h752 n

theorem h753 : Packed.run table [.left 0 405] z753 = some ⟨z754,405,0⟩ := by decide +kernel
theorem r753 (n : Nat) : run0 table (405*n+0) (z753.eval n) = some (z754.eval n) :=
  Packed.run_sound table [.left 0 405] h753 n

theorem h754 : Packed.run table [.steps 64] z754 = some ⟨z755,0,64⟩ := by decide +kernel
theorem r754 (n : Nat) : run0 table (0*n+64) (z754.eval n) = some (z755.eval n) :=
  Packed.run_sound table [.steps 64] h754 n

theorem h755 : Packed.run table [.steps 64] z755 = some ⟨z756,0,64⟩ := by decide +kernel
theorem r755 (n : Nat) : run0 table (0*n+64) (z755.eval n) = some (z756.eval n) :=
  Packed.run_sound table [.steps 64] h755 n

theorem h756 : Packed.run table [.steps 37] z756 = some ⟨z757,0,37⟩ := by decide +kernel
theorem r756 (n : Nat) : run0 table (0*n+37) (z756.eval n) = some (z757.eval n) :=
  Packed.run_sound table [.steps 37] h756 n

theorem h757 : Packed.run table [.right 1 255] z757 = some ⟨z758,255,0⟩ := by decide +kernel
theorem r757 (n : Nat) : run0 table (255*n+0) (z757.eval n) = some (z758.eval n) :=
  Packed.run_sound table [.right 1 255] h757 n

theorem h758 : Packed.run table [.steps 64] z758 = some ⟨z759,0,64⟩ := by decide +kernel
theorem r758 (n : Nat) : run0 table (0*n+64) (z758.eval n) = some (z759.eval n) :=
  Packed.run_sound table [.steps 64] h758 n

theorem h759 : Packed.run table [.steps 64] z759 = some ⟨z760,0,64⟩ := by decide +kernel
theorem r759 (n : Nat) : run0 table (0*n+64) (z759.eval n) = some (z760.eval n) :=
  Packed.run_sound table [.steps 64] h759 n

theorem h760 : Packed.run table [.steps 64] z760 = some ⟨z761,0,64⟩ := by decide +kernel
theorem r760 (n : Nat) : run0 table (0*n+64) (z760.eval n) = some (z761.eval n) :=
  Packed.run_sound table [.steps 64] h760 n

theorem h761 : Packed.run table [.steps 58] z761 = some ⟨z762,0,58⟩ := by decide +kernel
theorem r761 (n : Nat) : run0 table (0*n+58) (z761.eval n) = some (z762.eval n) :=
  Packed.run_sound table [.steps 58] h761 n

theorem h762 : Packed.run table [.steps 64] z762 = some ⟨z763,0,64⟩ := by decide +kernel
theorem r762 (n : Nat) : run0 table (0*n+64) (z762.eval n) = some (z763.eval n) :=
  Packed.run_sound table [.steps 64] h762 n

theorem h763 : Packed.run table [.steps 64] z763 = some ⟨z764,0,64⟩ := by decide +kernel
theorem r763 (n : Nat) : run0 table (0*n+64) (z763.eval n) = some (z764.eval n) :=
  Packed.run_sound table [.steps 64] h763 n

theorem h764 : Packed.run table [.steps 64] z764 = some ⟨z765,0,64⟩ := by decide +kernel
theorem r764 (n : Nat) : run0 table (0*n+64) (z764.eval n) = some (z765.eval n) :=
  Packed.run_sound table [.steps 64] h764 n

theorem h765 : Packed.run table [.steps 58] z765 = some ⟨z766,0,58⟩ := by decide +kernel
theorem r765 (n : Nat) : run0 table (0*n+58) (z765.eval n) = some (z766.eval n) :=
  Packed.run_sound table [.steps 58] h765 n

theorem h766 : Packed.run table [.steps 64] z766 = some ⟨z767,0,64⟩ := by decide +kernel
theorem r766 (n : Nat) : run0 table (0*n+64) (z766.eval n) = some (z767.eval n) :=
  Packed.run_sound table [.steps 64] h766 n

theorem h767 : Packed.run table [.steps 64] z767 = some ⟨z768,0,64⟩ := by decide +kernel
theorem r767 (n : Nat) : run0 table (0*n+64) (z767.eval n) = some (z768.eval n) :=
  Packed.run_sound table [.steps 64] h767 n

theorem part752 (n : Nat) : run0 table (660*n+856) (z752.eval n) = some (z768.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r752 n) (r753 n)) (affineJoin (r754 n) (r755 n))) (affineJoin (affineJoin (r756 n) (r757 n)) (affineJoin (r758 n) (r759 n)))) (affineJoin (affineJoin (affineJoin (r760 n) (r761 n)) (affineJoin (r762 n) (r763 n))) (affineJoin (affineJoin (r764 n) (r765 n)) (affineJoin (r766 n) (r767 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

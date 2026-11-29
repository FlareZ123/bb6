import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h768 : Packed.run table [.steps 4] z768 = some ⟨z769,0,4⟩ := by decide +kernel
theorem r768 (n : Nat) : run0 table (0*n+4) (z768.eval n) = some (z769.eval n) :=
  Packed.run_sound table [.steps 4] h768 n

theorem h769 : Packed.run table [.left 0 405] z769 = some ⟨z770,405,0⟩ := by decide +kernel
theorem r769 (n : Nat) : run0 table (405*n+0) (z769.eval n) = some (z770.eval n) :=
  Packed.run_sound table [.left 0 405] h769 n

theorem h770 : Packed.run table [.steps 64] z770 = some ⟨z771,0,64⟩ := by decide +kernel
theorem r770 (n : Nat) : run0 table (0*n+64) (z770.eval n) = some (z771.eval n) :=
  Packed.run_sound table [.steps 64] h770 n

theorem h771 : Packed.run table [.steps 64] z771 = some ⟨z772,0,64⟩ := by decide +kernel
theorem r771 (n : Nat) : run0 table (0*n+64) (z771.eval n) = some (z772.eval n) :=
  Packed.run_sound table [.steps 64] h771 n

theorem h772 : Packed.run table [.steps 35] z772 = some ⟨z773,0,35⟩ := by decide +kernel
theorem r772 (n : Nat) : run0 table (0*n+35) (z772.eval n) = some (z773.eval n) :=
  Packed.run_sound table [.steps 35] h772 n

theorem h773 : Packed.run table [.right 2 255] z773 = some ⟨z774,255,0⟩ := by decide +kernel
theorem r773 (n : Nat) : run0 table (255*n+0) (z773.eval n) = some (z774.eval n) :=
  Packed.run_sound table [.right 2 255] h773 n

theorem h774 : Packed.run table [.steps 64] z774 = some ⟨z775,0,64⟩ := by decide +kernel
theorem r774 (n : Nat) : run0 table (0*n+64) (z774.eval n) = some (z775.eval n) :=
  Packed.run_sound table [.steps 64] h774 n

theorem h775 : Packed.run table [.steps 64] z775 = some ⟨z776,0,64⟩ := by decide +kernel
theorem r775 (n : Nat) : run0 table (0*n+64) (z775.eval n) = some (z776.eval n) :=
  Packed.run_sound table [.steps 64] h775 n

theorem h776 : Packed.run table [.steps 64] z776 = some ⟨z777,0,64⟩ := by decide +kernel
theorem r776 (n : Nat) : run0 table (0*n+64) (z776.eval n) = some (z777.eval n) :=
  Packed.run_sound table [.steps 64] h776 n

theorem h777 : Packed.run table [.steps 58] z777 = some ⟨z778,0,58⟩ := by decide +kernel
theorem r777 (n : Nat) : run0 table (0*n+58) (z777.eval n) = some (z778.eval n) :=
  Packed.run_sound table [.steps 58] h777 n

theorem h778 : Packed.run table [.steps 64] z778 = some ⟨z779,0,64⟩ := by decide +kernel
theorem r778 (n : Nat) : run0 table (0*n+64) (z778.eval n) = some (z779.eval n) :=
  Packed.run_sound table [.steps 64] h778 n

theorem h779 : Packed.run table [.steps 64] z779 = some ⟨z780,0,64⟩ := by decide +kernel
theorem r779 (n : Nat) : run0 table (0*n+64) (z779.eval n) = some (z780.eval n) :=
  Packed.run_sound table [.steps 64] h779 n

theorem h780 : Packed.run table [.steps 64] z780 = some ⟨z781,0,64⟩ := by decide +kernel
theorem r780 (n : Nat) : run0 table (0*n+64) (z780.eval n) = some (z781.eval n) :=
  Packed.run_sound table [.steps 64] h780 n

theorem h781 : Packed.run table [.steps 58] z781 = some ⟨z782,0,58⟩ := by decide +kernel
theorem r781 (n : Nat) : run0 table (0*n+58) (z781.eval n) = some (z782.eval n) :=
  Packed.run_sound table [.steps 58] h781 n

theorem h782 : Packed.run table [.steps 64] z782 = some ⟨z783,0,64⟩ := by decide +kernel
theorem r782 (n : Nat) : run0 table (0*n+64) (z782.eval n) = some (z783.eval n) :=
  Packed.run_sound table [.steps 64] h782 n

theorem h783 : Packed.run table [.steps 64] z783 = some ⟨z784,0,64⟩ := by decide +kernel
theorem r783 (n : Nat) : run0 table (0*n+64) (z783.eval n) = some (z784.eval n) :=
  Packed.run_sound table [.steps 64] h783 n

theorem part768 (n : Nat) : run0 table (660*n+795) (z768.eval n) = some (z784.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r768 n) (r769 n)) (affineJoin (r770 n) (r771 n))) (affineJoin (affineJoin (r772 n) (r773 n)) (affineJoin (r774 n) (r775 n)))) (affineJoin (affineJoin (affineJoin (r776 n) (r777 n)) (affineJoin (r778 n) (r779 n))) (affineJoin (affineJoin (r780 n) (r781 n)) (affineJoin (r782 n) (r783 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

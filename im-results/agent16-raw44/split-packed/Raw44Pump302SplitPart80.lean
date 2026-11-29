import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h80 : Packed.run table [.steps 64] z80 = some ⟨z81,0,64⟩ := by decide +kernel
theorem r80 (n : Nat) : run0 table (0*n+64) (z80.eval n) = some (z81.eval n) :=
  Packed.run_sound table [.steps 64] h80 n

theorem h81 : Packed.run table [.steps 56] z81 = some ⟨z82,0,56⟩ := by decide +kernel
theorem r81 (n : Nat) : run0 table (0*n+56) (z81.eval n) = some (z82.eval n) :=
  Packed.run_sound table [.steps 56] h81 n

theorem h82 : Packed.run table [.left 0 405] z82 = some ⟨z83,405,0⟩ := by decide +kernel
theorem r82 (n : Nat) : run0 table (405*n+0) (z82.eval n) = some (z83.eval n) :=
  Packed.run_sound table [.left 0 405] h82 n

theorem h83 : Packed.run table [.steps 64] z83 = some ⟨z84,0,64⟩ := by decide +kernel
theorem r83 (n : Nat) : run0 table (0*n+64) (z83.eval n) = some (z84.eval n) :=
  Packed.run_sound table [.steps 64] h83 n

theorem h84 : Packed.run table [.steps 64] z84 = some ⟨z85,0,64⟩ := by decide +kernel
theorem r84 (n : Nat) : run0 table (0*n+64) (z84.eval n) = some (z85.eval n) :=
  Packed.run_sound table [.steps 64] h84 n

theorem h85 : Packed.run table [.steps 35] z85 = some ⟨z86,0,35⟩ := by decide +kernel
theorem r85 (n : Nat) : run0 table (0*n+35) (z85.eval n) = some (z86.eval n) :=
  Packed.run_sound table [.steps 35] h85 n

theorem h86 : Packed.run table [.right 2 255] z86 = some ⟨z87,255,0⟩ := by decide +kernel
theorem r86 (n : Nat) : run0 table (255*n+0) (z86.eval n) = some (z87.eval n) :=
  Packed.run_sound table [.right 2 255] h86 n

theorem h87 : Packed.run table [.steps 64] z87 = some ⟨z88,0,64⟩ := by decide +kernel
theorem r87 (n : Nat) : run0 table (0*n+64) (z87.eval n) = some (z88.eval n) :=
  Packed.run_sound table [.steps 64] h87 n

theorem h88 : Packed.run table [.steps 57] z88 = some ⟨z89,0,57⟩ := by decide +kernel
theorem r88 (n : Nat) : run0 table (0*n+57) (z88.eval n) = some (z89.eval n) :=
  Packed.run_sound table [.steps 57] h88 n

theorem h89 : Packed.run table [.left 0 405] z89 = some ⟨z90,405,0⟩ := by decide +kernel
theorem r89 (n : Nat) : run0 table (405*n+0) (z89.eval n) = some (z90.eval n) :=
  Packed.run_sound table [.left 0 405] h89 n

theorem h90 : Packed.run table [.steps 64] z90 = some ⟨z91,0,64⟩ := by decide +kernel
theorem r90 (n : Nat) : run0 table (0*n+64) (z90.eval n) = some (z91.eval n) :=
  Packed.run_sound table [.steps 64] h90 n

theorem h91 : Packed.run table [.steps 64] z91 = some ⟨z92,0,64⟩ := by decide +kernel
theorem r91 (n : Nat) : run0 table (0*n+64) (z91.eval n) = some (z92.eval n) :=
  Packed.run_sound table [.steps 64] h91 n

theorem h92 : Packed.run table [.steps 37] z92 = some ⟨z93,0,37⟩ := by decide +kernel
theorem r92 (n : Nat) : run0 table (0*n+37) (z92.eval n) = some (z93.eval n) :=
  Packed.run_sound table [.steps 37] h92 n

theorem h93 : Packed.run table [.right 1 255] z93 = some ⟨z94,255,0⟩ := by decide +kernel
theorem r93 (n : Nat) : run0 table (255*n+0) (z93.eval n) = some (z94.eval n) :=
  Packed.run_sound table [.right 1 255] h93 n

theorem h94 : Packed.run table [.steps 64] z94 = some ⟨z95,0,64⟩ := by decide +kernel
theorem r94 (n : Nat) : run0 table (0*n+64) (z94.eval n) = some (z95.eval n) :=
  Packed.run_sound table [.steps 64] h94 n

theorem h95 : Packed.run table [.steps 64] z95 = some ⟨z96,0,64⟩ := by decide +kernel
theorem r95 (n : Nat) : run0 table (0*n+64) (z95.eval n) = some (z96.eval n) :=
  Packed.run_sound table [.steps 64] h95 n

theorem part80 (n : Nat) : run0 table (1320*n+697) (z80.eval n) = some (z96.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r80 n) (r81 n)) (affineJoin (r82 n) (r83 n))) (affineJoin (affineJoin (r84 n) (r85 n)) (affineJoin (r86 n) (r87 n)))) (affineJoin (affineJoin (affineJoin (r88 n) (r89 n)) (affineJoin (r90 n) (r91 n))) (affineJoin (affineJoin (r92 n) (r93 n)) (affineJoin (r94 n) (r95 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

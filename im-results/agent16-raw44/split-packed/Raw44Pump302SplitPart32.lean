import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h32 : Packed.run table [.right 1 255] z32 = some ⟨z33,255,0⟩ := by decide +kernel
theorem r32 (n : Nat) : run0 table (255*n+0) (z32.eval n) = some (z33.eval n) :=
  Packed.run_sound table [.right 1 255] h32 n

theorem h33 : Packed.run table [.steps 64] z33 = some ⟨z34,0,64⟩ := by decide +kernel
theorem r33 (n : Nat) : run0 table (0*n+64) (z33.eval n) = some (z34.eval n) :=
  Packed.run_sound table [.steps 64] h33 n

theorem h34 : Packed.run table [.steps 64] z34 = some ⟨z35,0,64⟩ := by decide +kernel
theorem r34 (n : Nat) : run0 table (0*n+64) (z34.eval n) = some (z35.eval n) :=
  Packed.run_sound table [.steps 64] h34 n

theorem h35 : Packed.run table [.steps 64] z35 = some ⟨z36,0,64⟩ := by decide +kernel
theorem r35 (n : Nat) : run0 table (0*n+64) (z35.eval n) = some (z36.eval n) :=
  Packed.run_sound table [.steps 64] h35 n

theorem h36 : Packed.run table [.steps 12] z36 = some ⟨z37,0,12⟩ := by decide +kernel
theorem r36 (n : Nat) : run0 table (0*n+12) (z36.eval n) = some (z37.eval n) :=
  Packed.run_sound table [.steps 12] h36 n

theorem h37 : Packed.run table [.left 0 405] z37 = some ⟨z38,405,0⟩ := by decide +kernel
theorem r37 (n : Nat) : run0 table (405*n+0) (z37.eval n) = some (z38.eval n) :=
  Packed.run_sound table [.left 0 405] h37 n

theorem h38 : Packed.run table [.steps 64] z38 = some ⟨z39,0,64⟩ := by decide +kernel
theorem r38 (n : Nat) : run0 table (0*n+64) (z38.eval n) = some (z39.eval n) :=
  Packed.run_sound table [.steps 64] h38 n

theorem h39 : Packed.run table [.steps 64] z39 = some ⟨z40,0,64⟩ := by decide +kernel
theorem r39 (n : Nat) : run0 table (0*n+64) (z39.eval n) = some (z40.eval n) :=
  Packed.run_sound table [.steps 64] h39 n

theorem h40 : Packed.run table [.steps 35] z40 = some ⟨z41,0,35⟩ := by decide +kernel
theorem r40 (n : Nat) : run0 table (0*n+35) (z40.eval n) = some (z41.eval n) :=
  Packed.run_sound table [.steps 35] h40 n

theorem h41 : Packed.run table [.right 2 255] z41 = some ⟨z42,255,0⟩ := by decide +kernel
theorem r41 (n : Nat) : run0 table (255*n+0) (z41.eval n) = some (z42.eval n) :=
  Packed.run_sound table [.right 2 255] h41 n

theorem h42 : Packed.run table [.steps 64] z42 = some ⟨z43,0,64⟩ := by decide +kernel
theorem r42 (n : Nat) : run0 table (0*n+64) (z42.eval n) = some (z43.eval n) :=
  Packed.run_sound table [.steps 64] h42 n

theorem h43 : Packed.run table [.steps 13] z43 = some ⟨z44,0,13⟩ := by decide +kernel
theorem r43 (n : Nat) : run0 table (0*n+13) (z43.eval n) = some (z44.eval n) :=
  Packed.run_sound table [.steps 13] h43 n

theorem h44 : Packed.run table [.left 0 405] z44 = some ⟨z45,405,0⟩ := by decide +kernel
theorem r44 (n : Nat) : run0 table (405*n+0) (z44.eval n) = some (z45.eval n) :=
  Packed.run_sound table [.left 0 405] h44 n

theorem h45 : Packed.run table [.steps 64] z45 = some ⟨z46,0,64⟩ := by decide +kernel
theorem r45 (n : Nat) : run0 table (0*n+64) (z45.eval n) = some (z46.eval n) :=
  Packed.run_sound table [.steps 64] h45 n

theorem h46 : Packed.run table [.steps 64] z46 = some ⟨z47,0,64⟩ := by decide +kernel
theorem r46 (n : Nat) : run0 table (0*n+64) (z46.eval n) = some (z47.eval n) :=
  Packed.run_sound table [.steps 64] h46 n

theorem h47 : Packed.run table [.steps 37] z47 = some ⟨z48,0,37⟩ := by decide +kernel
theorem r47 (n : Nat) : run0 table (0*n+37) (z47.eval n) = some (z48.eval n) :=
  Packed.run_sound table [.steps 37] h47 n

theorem part32 (n : Nat) : run0 table (1320*n+609) (z32.eval n) = some (z48.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r32 n) (r33 n)) (affineJoin (r34 n) (r35 n))) (affineJoin (affineJoin (r36 n) (r37 n)) (affineJoin (r38 n) (r39 n)))) (affineJoin (affineJoin (affineJoin (r40 n) (r41 n)) (affineJoin (r42 n) (r43 n))) (affineJoin (affineJoin (r44 n) (r45 n)) (affineJoin (r46 n) (r47 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

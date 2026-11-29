import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h16 : Packed.run table [.left 0 405] z16 = some ⟨z17,405,0⟩ := by decide +kernel
theorem r16 (n : Nat) : run0 table (405*n+0) (z16.eval n) = some (z17.eval n) :=
  Packed.run_sound table [.left 0 405] h16 n

theorem h17 : Packed.run table [.steps 64] z17 = some ⟨z18,0,64⟩ := by decide +kernel
theorem r17 (n : Nat) : run0 table (0*n+64) (z17.eval n) = some (z18.eval n) :=
  Packed.run_sound table [.steps 64] h17 n

theorem h18 : Packed.run table [.steps 64] z18 = some ⟨z19,0,64⟩ := by decide +kernel
theorem r18 (n : Nat) : run0 table (0*n+64) (z18.eval n) = some (z19.eval n) :=
  Packed.run_sound table [.steps 64] h18 n

theorem h19 : Packed.run table [.steps 37] z19 = some ⟨z20,0,37⟩ := by decide +kernel
theorem r19 (n : Nat) : run0 table (0*n+37) (z19.eval n) = some (z20.eval n) :=
  Packed.run_sound table [.steps 37] h19 n

theorem h20 : Packed.run table [.right 1 255] z20 = some ⟨z21,255,0⟩ := by decide +kernel
theorem r20 (n : Nat) : run0 table (255*n+0) (z20.eval n) = some (z21.eval n) :=
  Packed.run_sound table [.right 1 255] h20 n

theorem h21 : Packed.run table [.steps 56] z21 = some ⟨z22,0,56⟩ := by decide +kernel
theorem r21 (n : Nat) : run0 table (0*n+56) (z21.eval n) = some (z22.eval n) :=
  Packed.run_sound table [.steps 56] h21 n

theorem h22 : Packed.run table [.left 0 405] z22 = some ⟨z23,405,0⟩ := by decide +kernel
theorem r22 (n : Nat) : run0 table (405*n+0) (z22.eval n) = some (z23.eval n) :=
  Packed.run_sound table [.left 0 405] h22 n

theorem h23 : Packed.run table [.steps 64] z23 = some ⟨z24,0,64⟩ := by decide +kernel
theorem r23 (n : Nat) : run0 table (0*n+64) (z23.eval n) = some (z24.eval n) :=
  Packed.run_sound table [.steps 64] h23 n

theorem h24 : Packed.run table [.steps 64] z24 = some ⟨z25,0,64⟩ := by decide +kernel
theorem r24 (n : Nat) : run0 table (0*n+64) (z24.eval n) = some (z25.eval n) :=
  Packed.run_sound table [.steps 64] h24 n

theorem h25 : Packed.run table [.steps 35] z25 = some ⟨z26,0,35⟩ := by decide +kernel
theorem r25 (n : Nat) : run0 table (0*n+35) (z25.eval n) = some (z26.eval n) :=
  Packed.run_sound table [.steps 35] h25 n

theorem h26 : Packed.run table [.right 2 255] z26 = some ⟨z27,255,0⟩ := by decide +kernel
theorem r26 (n : Nat) : run0 table (255*n+0) (z26.eval n) = some (z27.eval n) :=
  Packed.run_sound table [.right 2 255] h26 n

theorem h27 : Packed.run table [.steps 63] z27 = some ⟨z28,0,63⟩ := by decide +kernel
theorem r27 (n : Nat) : run0 table (0*n+63) (z27.eval n) = some (z28.eval n) :=
  Packed.run_sound table [.steps 63] h27 n

theorem h28 : Packed.run table [.left 0 405] z28 = some ⟨z29,405,0⟩ := by decide +kernel
theorem r28 (n : Nat) : run0 table (405*n+0) (z28.eval n) = some (z29.eval n) :=
  Packed.run_sound table [.left 0 405] h28 n

theorem h29 : Packed.run table [.steps 64] z29 = some ⟨z30,0,64⟩ := by decide +kernel
theorem r29 (n : Nat) : run0 table (0*n+64) (z29.eval n) = some (z30.eval n) :=
  Packed.run_sound table [.steps 64] h29 n

theorem h30 : Packed.run table [.steps 64] z30 = some ⟨z31,0,64⟩ := by decide +kernel
theorem r30 (n : Nat) : run0 table (0*n+64) (z30.eval n) = some (z31.eval n) :=
  Packed.run_sound table [.steps 64] h30 n

theorem h31 : Packed.run table [.steps 37] z31 = some ⟨z32,0,37⟩ := by decide +kernel
theorem r31 (n : Nat) : run0 table (0*n+37) (z31.eval n) = some (z32.eval n) :=
  Packed.run_sound table [.steps 37] h31 n

theorem part16 (n : Nat) : run0 table (1725*n+612) (z16.eval n) = some (z32.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r16 n) (r17 n)) (affineJoin (r18 n) (r19 n))) (affineJoin (affineJoin (r20 n) (r21 n)) (affineJoin (r22 n) (r23 n)))) (affineJoin (affineJoin (affineJoin (r24 n) (r25 n)) (affineJoin (r26 n) (r27 n))) (affineJoin (affineJoin (r28 n) (r29 n)) (affineJoin (r30 n) (r31 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

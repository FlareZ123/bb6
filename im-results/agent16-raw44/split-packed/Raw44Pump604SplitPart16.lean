import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h16 : Packed.run table [.steps 57] z16 = some ⟨z17,0,57⟩ := by decide +kernel
theorem r16 (n : Nat) : run0 table (0*n+57) (z16.eval n) = some (z17.eval n) :=
  Packed.run_sound table [.steps 57] h16 n

theorem h17 : Packed.run table [.right 1 182] z17 = some ⟨z18,182,0⟩ := by decide +kernel
theorem r17 (n : Nat) : run0 table (182*n+0) (z17.eval n) = some (z18.eval n) :=
  Packed.run_sound table [.right 1 182] h17 n

theorem h18 : Packed.run table [.steps 23] z18 = some ⟨z19,0,23⟩ := by decide +kernel
theorem r18 (n : Nat) : run0 table (0*n+23) (z18.eval n) = some (z19.eval n) :=
  Packed.run_sound table [.steps 23] h18 n

theorem h19 : Packed.run table [.right 1 50] z19 = some ⟨z20,50,0⟩ := by decide +kernel
theorem r19 (n : Nat) : run0 table (50*n+0) (z19.eval n) = some (z20.eval n) :=
  Packed.run_sound table [.right 1 50] h19 n

theorem h20 : Packed.run table [.steps 32] z20 = some ⟨z21,0,32⟩ := by decide +kernel
theorem r20 (n : Nat) : run0 table (0*n+32) (z20.eval n) = some (z21.eval n) :=
  Packed.run_sound table [.steps 32] h20 n

theorem h21 : Packed.run table [.left 1 90] z21 = some ⟨z22,90,0⟩ := by decide +kernel
theorem r21 (n : Nat) : run0 table (90*n+0) (z21.eval n) = some (z22.eval n) :=
  Packed.run_sound table [.left 1 90] h21 n

theorem h22 : Packed.run table [.steps 33] z22 = some ⟨z23,0,33⟩ := by decide +kernel
theorem r22 (n : Nat) : run0 table (0*n+33) (z22.eval n) = some (z23.eval n) :=
  Packed.run_sound table [.steps 33] h22 n

theorem h23 : Packed.run table [.left 0 266] z23 = some ⟨z24,266,0⟩ := by decide +kernel
theorem r23 (n : Nat) : run0 table (266*n+0) (z23.eval n) = some (z24.eval n) :=
  Packed.run_sound table [.left 0 266] h23 n

theorem h24 : Packed.run table [.steps 64] z24 = some ⟨z25,0,64⟩ := by decide +kernel
theorem r24 (n : Nat) : run0 table (0*n+64) (z24.eval n) = some (z25.eval n) :=
  Packed.run_sound table [.steps 64] h24 n

theorem h25 : Packed.run table [.steps 64] z25 = some ⟨z26,0,64⟩ := by decide +kernel
theorem r25 (n : Nat) : run0 table (0*n+64) (z25.eval n) = some (z26.eval n) :=
  Packed.run_sound table [.steps 64] h25 n

theorem h26 : Packed.run table [.steps 17] z26 = some ⟨z27,0,17⟩ := by decide +kernel
theorem r26 (n : Nat) : run0 table (0*n+17) (z26.eval n) = some (z27.eval n) :=
  Packed.run_sound table [.steps 17] h26 n

theorem h27 : Packed.run table [.right 1 182] z27 = some ⟨z28,182,0⟩ := by decide +kernel
theorem r27 (n : Nat) : run0 table (182*n+0) (z27.eval n) = some (z28.eval n) :=
  Packed.run_sound table [.right 1 182] h27 n

theorem h28 : Packed.run table [.steps 23] z28 = some ⟨z29,0,23⟩ := by decide +kernel
theorem r28 (n : Nat) : run0 table (0*n+23) (z28.eval n) = some (z29.eval n) :=
  Packed.run_sound table [.steps 23] h28 n

theorem h29 : Packed.run table [.right 1 50] z29 = some ⟨z30,50,0⟩ := by decide +kernel
theorem r29 (n : Nat) : run0 table (50*n+0) (z29.eval n) = some (z30.eval n) :=
  Packed.run_sound table [.right 1 50] h29 n

theorem h30 : Packed.run table [.steps 32] z30 = some ⟨z31,0,32⟩ := by decide +kernel
theorem r30 (n : Nat) : run0 table (0*n+32) (z30.eval n) = some (z31.eval n) :=
  Packed.run_sound table [.steps 32] h30 n

theorem h31 : Packed.run table [.left 1 90] z31 = some ⟨z32,90,0⟩ := by decide +kernel
theorem r31 (n : Nat) : run0 table (90*n+0) (z31.eval n) = some (z32.eval n) :=
  Packed.run_sound table [.left 1 90] h31 n

theorem part16 (n : Nat) : run0 table (910*n+345) (z16.eval n) = some (z32.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r16 n) (r17 n)) (affineJoin (r18 n) (r19 n))) (affineJoin (affineJoin (r20 n) (r21 n)) (affineJoin (r22 n) (r23 n)))) (affineJoin (affineJoin (affineJoin (r24 n) (r25 n)) (affineJoin (r26 n) (r27 n))) (affineJoin (affineJoin (r28 n) (r29 n)) (affineJoin (r30 n) (r31 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

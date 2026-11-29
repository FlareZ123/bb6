import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h0 : Packed.run table [.steps 42] z0 = some ⟨z1,0,42⟩ := by decide +kernel
theorem r0 (n : Nat) : run0 table (0*n+42) (z0.eval n) = some (z1.eval n) :=
  Packed.run_sound table [.steps 42] h0 n

theorem h1 : Packed.run table [.right 1 255] z1 = some ⟨z2,255,0⟩ := by decide +kernel
theorem r1 (n : Nat) : run0 table (255*n+0) (z1.eval n) = some (z2.eval n) :=
  Packed.run_sound table [.right 1 255] h1 n

theorem h2 : Packed.run table [.steps 36] z2 = some ⟨z3,0,36⟩ := by decide +kernel
theorem r2 (n : Nat) : run0 table (0*n+36) (z2.eval n) = some (z3.eval n) :=
  Packed.run_sound table [.steps 36] h2 n

theorem h3 : Packed.run table [.left 0 405] z3 = some ⟨z4,405,0⟩ := by decide +kernel
theorem r3 (n : Nat) : run0 table (405*n+0) (z3.eval n) = some (z4.eval n) :=
  Packed.run_sound table [.left 0 405] h3 n

theorem h4 : Packed.run table [.steps 64] z4 = some ⟨z5,0,64⟩ := by decide +kernel
theorem r4 (n : Nat) : run0 table (0*n+64) (z4.eval n) = some (z5.eval n) :=
  Packed.run_sound table [.steps 64] h4 n

theorem h5 : Packed.run table [.steps 64] z5 = some ⟨z6,0,64⟩ := by decide +kernel
theorem r5 (n : Nat) : run0 table (0*n+64) (z5.eval n) = some (z6.eval n) :=
  Packed.run_sound table [.steps 64] h5 n

theorem h6 : Packed.run table [.steps 35] z6 = some ⟨z7,0,35⟩ := by decide +kernel
theorem r6 (n : Nat) : run0 table (0*n+35) (z6.eval n) = some (z7.eval n) :=
  Packed.run_sound table [.steps 35] h6 n

theorem h7 : Packed.run table [.right 1 255] z7 = some ⟨z8,255,0⟩ := by decide +kernel
theorem r7 (n : Nat) : run0 table (255*n+0) (z7.eval n) = some (z8.eval n) :=
  Packed.run_sound table [.right 1 255] h7 n

theorem h8 : Packed.run table [.steps 44] z8 = some ⟨z9,0,44⟩ := by decide +kernel
theorem r8 (n : Nat) : run0 table (0*n+44) (z8.eval n) = some (z9.eval n) :=
  Packed.run_sound table [.steps 44] h8 n

theorem h9 : Packed.run table [.left 0 405] z9 = some ⟨z10,405,0⟩ := by decide +kernel
theorem r9 (n : Nat) : run0 table (405*n+0) (z9.eval n) = some (z10.eval n) :=
  Packed.run_sound table [.left 0 405] h9 n

theorem h10 : Packed.run table [.steps 64] z10 = some ⟨z11,0,64⟩ := by decide +kernel
theorem r10 (n : Nat) : run0 table (0*n+64) (z10.eval n) = some (z11.eval n) :=
  Packed.run_sound table [.steps 64] h10 n

theorem h11 : Packed.run table [.steps 64] z11 = some ⟨z12,0,64⟩ := by decide +kernel
theorem r11 (n : Nat) : run0 table (0*n+64) (z11.eval n) = some (z12.eval n) :=
  Packed.run_sound table [.steps 64] h11 n

theorem h12 : Packed.run table [.steps 33] z12 = some ⟨z13,0,33⟩ := by decide +kernel
theorem r12 (n : Nat) : run0 table (0*n+33) (z12.eval n) = some (z13.eval n) :=
  Packed.run_sound table [.steps 33] h12 n

theorem h13 : Packed.run table [.right 1 255] z13 = some ⟨z14,255,0⟩ := by decide +kernel
theorem r13 (n : Nat) : run0 table (255*n+0) (z13.eval n) = some (z14.eval n) :=
  Packed.run_sound table [.right 1 255] h13 n

theorem h14 : Packed.run table [.steps 64] z14 = some ⟨z15,0,64⟩ := by decide +kernel
theorem r14 (n : Nat) : run0 table (0*n+64) (z14.eval n) = some (z15.eval n) :=
  Packed.run_sound table [.steps 64] h14 n

theorem h15 : Packed.run table [.steps 48] z15 = some ⟨z16,0,48⟩ := by decide +kernel
theorem r15 (n : Nat) : run0 table (0*n+48) (z15.eval n) = some (z16.eval n) :=
  Packed.run_sound table [.steps 48] h15 n

theorem part0 (n : Nat) : run0 table (1575*n+558) (z0.eval n) = some (z16.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r0 n) (r1 n)) (affineJoin (r2 n) (r3 n))) (affineJoin (affineJoin (r4 n) (r5 n)) (affineJoin (r6 n) (r7 n)))) (affineJoin (affineJoin (affineJoin (r8 n) (r9 n)) (affineJoin (r10 n) (r11 n))) (affineJoin (affineJoin (r12 n) (r13 n)) (affineJoin (r14 n) (r15 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

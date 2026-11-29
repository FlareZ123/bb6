import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h0 : Packed.run table [.steps 64] z0 = some ⟨z1,0,64⟩ := by decide +kernel
theorem r0 (n : Nat) : run0 table (0*n+64) (z0.eval n) = some (z1.eval n) :=
  Packed.run_sound table [.steps 64] h0 n

theorem h1 : Packed.run table [.steps 64] z1 = some ⟨z2,0,64⟩ := by decide +kernel
theorem r1 (n : Nat) : run0 table (0*n+64) (z1.eval n) = some (z2.eval n) :=
  Packed.run_sound table [.steps 64] h1 n

theorem h2 : Packed.run table [.steps 64] z2 = some ⟨z3,0,64⟩ := by decide +kernel
theorem r2 (n : Nat) : run0 table (0*n+64) (z2.eval n) = some (z3.eval n) :=
  Packed.run_sound table [.steps 64] h2 n

theorem h3 : Packed.run table [.steps 58] z3 = some ⟨z4,0,58⟩ := by decide +kernel
theorem r3 (n : Nat) : run0 table (0*n+58) (z3.eval n) = some (z4.eval n) :=
  Packed.run_sound table [.steps 58] h3 n

theorem h4 : Packed.run table [.steps 64] z4 = some ⟨z5,0,64⟩ := by decide +kernel
theorem r4 (n : Nat) : run0 table (0*n+64) (z4.eval n) = some (z5.eval n) :=
  Packed.run_sound table [.steps 64] h4 n

theorem h5 : Packed.run table [.steps 64] z5 = some ⟨z6,0,64⟩ := by decide +kernel
theorem r5 (n : Nat) : run0 table (0*n+64) (z5.eval n) = some (z6.eval n) :=
  Packed.run_sound table [.steps 64] h5 n

theorem h6 : Packed.run table [.steps 39] z6 = some ⟨z7,0,39⟩ := by decide +kernel
theorem r6 (n : Nat) : run0 table (0*n+39) (z6.eval n) = some (z7.eval n) :=
  Packed.run_sound table [.steps 39] h6 n

theorem h7 : Packed.run table [.right 1 182] z7 = some ⟨z8,182,0⟩ := by decide +kernel
theorem r7 (n : Nat) : run0 table (182*n+0) (z7.eval n) = some (z8.eval n) :=
  Packed.run_sound table [.right 1 182] h7 n

theorem h8 : Packed.run table [.steps 23] z8 = some ⟨z9,0,23⟩ := by decide +kernel
theorem r8 (n : Nat) : run0 table (0*n+23) (z8.eval n) = some (z9.eval n) :=
  Packed.run_sound table [.steps 23] h8 n

theorem h9 : Packed.run table [.right 1 50] z9 = some ⟨z10,50,0⟩ := by decide +kernel
theorem r9 (n : Nat) : run0 table (50*n+0) (z9.eval n) = some (z10.eval n) :=
  Packed.run_sound table [.right 1 50] h9 n

theorem h10 : Packed.run table [.steps 32] z10 = some ⟨z11,0,32⟩ := by decide +kernel
theorem r10 (n : Nat) : run0 table (0*n+32) (z10.eval n) = some (z11.eval n) :=
  Packed.run_sound table [.steps 32] h10 n

theorem h11 : Packed.run table [.left 1 90] z11 = some ⟨z12,90,0⟩ := by decide +kernel
theorem r11 (n : Nat) : run0 table (90*n+0) (z11.eval n) = some (z12.eval n) :=
  Packed.run_sound table [.left 1 90] h11 n

theorem h12 : Packed.run table [.steps 33] z12 = some ⟨z13,0,33⟩ := by decide +kernel
theorem r12 (n : Nat) : run0 table (0*n+33) (z12.eval n) = some (z13.eval n) :=
  Packed.run_sound table [.steps 33] h12 n

theorem h13 : Packed.run table [.left 0 266] z13 = some ⟨z14,266,0⟩ := by decide +kernel
theorem r13 (n : Nat) : run0 table (266*n+0) (z13.eval n) = some (z14.eval n) :=
  Packed.run_sound table [.left 0 266] h13 n

theorem h14 : Packed.run table [.steps 64] z14 = some ⟨z15,0,64⟩ := by decide +kernel
theorem r14 (n : Nat) : run0 table (0*n+64) (z14.eval n) = some (z15.eval n) :=
  Packed.run_sound table [.steps 64] h14 n

theorem h15 : Packed.run table [.steps 64] z15 = some ⟨z16,0,64⟩ := by decide +kernel
theorem r15 (n : Nat) : run0 table (0*n+64) (z15.eval n) = some (z16.eval n) :=
  Packed.run_sound table [.steps 64] h15 n

theorem part0 (n : Nat) : run0 table (588*n+633) (z0.eval n) = some (z16.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r0 n) (r1 n)) (affineJoin (r2 n) (r3 n))) (affineJoin (affineJoin (r4 n) (r5 n)) (affineJoin (r6 n) (r7 n)))) (affineJoin (affineJoin (affineJoin (r8 n) (r9 n)) (affineJoin (r10 n) (r11 n))) (affineJoin (affineJoin (r12 n) (r13 n)) (affineJoin (r14 n) (r15 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

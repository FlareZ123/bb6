import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h176 : Packed.run table [.right 1 50] z176 = some ⟨z177,50,0⟩ := by decide +kernel
theorem r176 (n : Nat) : run0 table (50*n+0) (z176.eval n) = some (z177.eval n) :=
  Packed.run_sound table [.right 1 50] h176 n

theorem h177 : Packed.run table [.steps 60] z177 = some ⟨z178,0,60⟩ := by decide +kernel
theorem r177 (n : Nat) : run0 table (0*n+60) (z177.eval n) = some (z178.eval n) :=
  Packed.run_sound table [.steps 60] h177 n

theorem h178 : Packed.run table [.left 1 90] z178 = some ⟨z179,90,0⟩ := by decide +kernel
theorem r178 (n : Nat) : run0 table (90*n+0) (z178.eval n) = some (z179.eval n) :=
  Packed.run_sound table [.left 1 90] h178 n

theorem h179 : Packed.run table [.steps 33] z179 = some ⟨z180,0,33⟩ := by decide +kernel
theorem r179 (n : Nat) : run0 table (0*n+33) (z179.eval n) = some (z180.eval n) :=
  Packed.run_sound table [.steps 33] h179 n

theorem h180 : Packed.run table [.left 0 266] z180 = some ⟨z181,266,0⟩ := by decide +kernel
theorem r180 (n : Nat) : run0 table (266*n+0) (z180.eval n) = some (z181.eval n) :=
  Packed.run_sound table [.left 0 266] h180 n

theorem h181 : Packed.run table [.steps 64] z181 = some ⟨z182,0,64⟩ := by decide +kernel
theorem r181 (n : Nat) : run0 table (0*n+64) (z181.eval n) = some (z182.eval n) :=
  Packed.run_sound table [.steps 64] h181 n

theorem h182 : Packed.run table [.steps 64] z182 = some ⟨z183,0,64⟩ := by decide +kernel
theorem r182 (n : Nat) : run0 table (0*n+64) (z182.eval n) = some (z183.eval n) :=
  Packed.run_sound table [.steps 64] h182 n

theorem h183 : Packed.run table [.steps 64] z183 = some ⟨z184,0,64⟩ := by decide +kernel
theorem r183 (n : Nat) : run0 table (0*n+64) (z183.eval n) = some (z184.eval n) :=
  Packed.run_sound table [.steps 64] h183 n

theorem h184 : Packed.run table [.steps 17] z184 = some ⟨z185,0,17⟩ := by decide +kernel
theorem r184 (n : Nat) : run0 table (0*n+17) (z184.eval n) = some (z185.eval n) :=
  Packed.run_sound table [.steps 17] h184 n

theorem h185 : Packed.run table [.right 1 182] z185 = some ⟨z186,182,0⟩ := by decide +kernel
theorem r185 (n : Nat) : run0 table (182*n+0) (z185.eval n) = some (z186.eval n) :=
  Packed.run_sound table [.right 1 182] h185 n

theorem h186 : Packed.run table [.steps 23] z186 = some ⟨z187,0,23⟩ := by decide +kernel
theorem r186 (n : Nat) : run0 table (0*n+23) (z186.eval n) = some (z187.eval n) :=
  Packed.run_sound table [.steps 23] h186 n

theorem h187 : Packed.run table [.right 1 50] z187 = some ⟨z188,50,0⟩ := by decide +kernel
theorem r187 (n : Nat) : run0 table (50*n+0) (z187.eval n) = some (z188.eval n) :=
  Packed.run_sound table [.right 1 50] h187 n

theorem h188 : Packed.run table [.steps 60] z188 = some ⟨z189,0,60⟩ := by decide +kernel
theorem r188 (n : Nat) : run0 table (0*n+60) (z188.eval n) = some (z189.eval n) :=
  Packed.run_sound table [.steps 60] h188 n

theorem h189 : Packed.run table [.left 1 90] z189 = some ⟨z190,90,0⟩ := by decide +kernel
theorem r189 (n : Nat) : run0 table (90*n+0) (z189.eval n) = some (z190.eval n) :=
  Packed.run_sound table [.left 1 90] h189 n

theorem h190 : Packed.run table [.steps 33] z190 = some ⟨z191,0,33⟩ := by decide +kernel
theorem r190 (n : Nat) : run0 table (0*n+33) (z190.eval n) = some (z191.eval n) :=
  Packed.run_sound table [.steps 33] h190 n

theorem h191 : Packed.run table [.left 0 266] z191 = some ⟨z192,266,0⟩ := by decide +kernel
theorem r191 (n : Nat) : run0 table (266*n+0) (z191.eval n) = some (z192.eval n) :=
  Packed.run_sound table [.left 0 266] h191 n

theorem part176 (n : Nat) : run0 table (994*n+418) (z176.eval n) = some (z192.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r176 n) (r177 n)) (affineJoin (r178 n) (r179 n))) (affineJoin (affineJoin (r180 n) (r181 n)) (affineJoin (r182 n) (r183 n)))) (affineJoin (affineJoin (affineJoin (r184 n) (r185 n)) (affineJoin (r186 n) (r187 n))) (affineJoin (affineJoin (r188 n) (r189 n)) (affineJoin (r190 n) (r191 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

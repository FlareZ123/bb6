import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h160 : Packed.run table [.steps 37] z160 = some ⟨z161,0,37⟩ := by decide +kernel
theorem r160 (n : Nat) : run0 table (0*n+37) (z160.eval n) = some (z161.eval n) :=
  Packed.run_sound table [.steps 37] h160 n

theorem h161 : Packed.run table [.right 1 255] z161 = some ⟨z162,255,0⟩ := by decide +kernel
theorem r161 (n : Nat) : run0 table (255*n+0) (z161.eval n) = some (z162.eval n) :=
  Packed.run_sound table [.right 1 255] h161 n

theorem h162 : Packed.run table [.steps 64] z162 = some ⟨z163,0,64⟩ := by decide +kernel
theorem r162 (n : Nat) : run0 table (0*n+64) (z162.eval n) = some (z163.eval n) :=
  Packed.run_sound table [.steps 64] h162 n

theorem h163 : Packed.run table [.steps 64] z163 = some ⟨z164,0,64⟩ := by decide +kernel
theorem r163 (n : Nat) : run0 table (0*n+64) (z163.eval n) = some (z164.eval n) :=
  Packed.run_sound table [.steps 64] h163 n

theorem h164 : Packed.run table [.steps 64] z164 = some ⟨z165,0,64⟩ := by decide +kernel
theorem r164 (n : Nat) : run0 table (0*n+64) (z164.eval n) = some (z165.eval n) :=
  Packed.run_sound table [.steps 64] h164 n

theorem h165 : Packed.run table [.left 0 405] z165 = some ⟨z166,405,0⟩ := by decide +kernel
theorem r165 (n : Nat) : run0 table (405*n+0) (z165.eval n) = some (z166.eval n) :=
  Packed.run_sound table [.left 0 405] h165 n

theorem h166 : Packed.run table [.steps 64] z166 = some ⟨z167,0,64⟩ := by decide +kernel
theorem r166 (n : Nat) : run0 table (0*n+64) (z166.eval n) = some (z167.eval n) :=
  Packed.run_sound table [.steps 64] h166 n

theorem h167 : Packed.run table [.steps 64] z167 = some ⟨z168,0,64⟩ := by decide +kernel
theorem r167 (n : Nat) : run0 table (0*n+64) (z167.eval n) = some (z168.eval n) :=
  Packed.run_sound table [.steps 64] h167 n

theorem h168 : Packed.run table [.steps 35] z168 = some ⟨z169,0,35⟩ := by decide +kernel
theorem r168 (n : Nat) : run0 table (0*n+35) (z168.eval n) = some (z169.eval n) :=
  Packed.run_sound table [.steps 35] h168 n

theorem h169 : Packed.run table [.right 2 255] z169 = some ⟨z170,255,0⟩ := by decide +kernel
theorem r169 (n : Nat) : run0 table (255*n+0) (z169.eval n) = some (z170.eval n) :=
  Packed.run_sound table [.right 2 255] h169 n

theorem h170 : Packed.run table [.steps 64] z170 = some ⟨z171,0,64⟩ := by decide +kernel
theorem r170 (n : Nat) : run0 table (0*n+64) (z170.eval n) = some (z171.eval n) :=
  Packed.run_sound table [.steps 64] h170 n

theorem h171 : Packed.run table [.steps 64] z171 = some ⟨z172,0,64⟩ := by decide +kernel
theorem r171 (n : Nat) : run0 table (0*n+64) (z171.eval n) = some (z172.eval n) :=
  Packed.run_sound table [.steps 64] h171 n

theorem h172 : Packed.run table [.steps 64] z172 = some ⟨z173,0,64⟩ := by decide +kernel
theorem r172 (n : Nat) : run0 table (0*n+64) (z172.eval n) = some (z173.eval n) :=
  Packed.run_sound table [.steps 64] h172 n

theorem h173 : Packed.run table [.steps 55] z173 = some ⟨z174,0,55⟩ := by decide +kernel
theorem r173 (n : Nat) : run0 table (0*n+55) (z173.eval n) = some (z174.eval n) :=
  Packed.run_sound table [.steps 55] h173 n

theorem h174 : Packed.run table [.left 0 405] z174 = some ⟨z175,405,0⟩ := by decide +kernel
theorem r174 (n : Nat) : run0 table (405*n+0) (z174.eval n) = some (z175.eval n) :=
  Packed.run_sound table [.left 0 405] h174 n

theorem h175 : Packed.run table [.steps 64] z175 = some ⟨z176,0,64⟩ := by decide +kernel
theorem r175 (n : Nat) : run0 table (0*n+64) (z175.eval n) = some (z176.eval n) :=
  Packed.run_sound table [.steps 64] h175 n

theorem part160 (n : Nat) : run0 table (1320*n+703) (z160.eval n) = some (z176.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r160 n) (r161 n)) (affineJoin (r162 n) (r163 n))) (affineJoin (affineJoin (r164 n) (r165 n)) (affineJoin (r166 n) (r167 n)))) (affineJoin (affineJoin (affineJoin (r168 n) (r169 n)) (affineJoin (r170 n) (r171 n))) (affineJoin (affineJoin (r172 n) (r173 n)) (affineJoin (r174 n) (r175 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

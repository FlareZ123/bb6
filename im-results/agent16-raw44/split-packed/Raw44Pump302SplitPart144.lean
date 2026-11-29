import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h144 : Packed.run table [.steps 37] z144 = some ⟨z145,0,37⟩ := by decide +kernel
theorem r144 (n : Nat) : run0 table (0*n+37) (z144.eval n) = some (z145.eval n) :=
  Packed.run_sound table [.steps 37] h144 n

theorem h145 : Packed.run table [.right 1 255] z145 = some ⟨z146,255,0⟩ := by decide +kernel
theorem r145 (n : Nat) : run0 table (255*n+0) (z145.eval n) = some (z146.eval n) :=
  Packed.run_sound table [.right 1 255] h145 n

theorem h146 : Packed.run table [.steps 64] z146 = some ⟨z147,0,64⟩ := by decide +kernel
theorem r146 (n : Nat) : run0 table (0*n+64) (z146.eval n) = some (z147.eval n) :=
  Packed.run_sound table [.steps 64] h146 n

theorem h147 : Packed.run table [.steps 64] z147 = some ⟨z148,0,64⟩ := by decide +kernel
theorem r147 (n : Nat) : run0 table (0*n+64) (z147.eval n) = some (z148.eval n) :=
  Packed.run_sound table [.steps 64] h147 n

theorem h148 : Packed.run table [.steps 46] z148 = some ⟨z149,0,46⟩ := by decide +kernel
theorem r148 (n : Nat) : run0 table (0*n+46) (z148.eval n) = some (z149.eval n) :=
  Packed.run_sound table [.steps 46] h148 n

theorem h149 : Packed.run table [.left 0 405] z149 = some ⟨z150,405,0⟩ := by decide +kernel
theorem r149 (n : Nat) : run0 table (405*n+0) (z149.eval n) = some (z150.eval n) :=
  Packed.run_sound table [.left 0 405] h149 n

theorem h150 : Packed.run table [.steps 64] z150 = some ⟨z151,0,64⟩ := by decide +kernel
theorem r150 (n : Nat) : run0 table (0*n+64) (z150.eval n) = some (z151.eval n) :=
  Packed.run_sound table [.steps 64] h150 n

theorem h151 : Packed.run table [.steps 64] z151 = some ⟨z152,0,64⟩ := by decide +kernel
theorem r151 (n : Nat) : run0 table (0*n+64) (z151.eval n) = some (z152.eval n) :=
  Packed.run_sound table [.steps 64] h151 n

theorem h152 : Packed.run table [.steps 35] z152 = some ⟨z153,0,35⟩ := by decide +kernel
theorem r152 (n : Nat) : run0 table (0*n+35) (z152.eval n) = some (z153.eval n) :=
  Packed.run_sound table [.steps 35] h152 n

theorem h153 : Packed.run table [.right 2 255] z153 = some ⟨z154,255,0⟩ := by decide +kernel
theorem r153 (n : Nat) : run0 table (255*n+0) (z153.eval n) = some (z154.eval n) :=
  Packed.run_sound table [.right 2 255] h153 n

theorem h154 : Packed.run table [.steps 64] z154 = some ⟨z155,0,64⟩ := by decide +kernel
theorem r154 (n : Nat) : run0 table (0*n+64) (z154.eval n) = some (z155.eval n) :=
  Packed.run_sound table [.steps 64] h154 n

theorem h155 : Packed.run table [.steps 64] z155 = some ⟨z156,0,64⟩ := by decide +kernel
theorem r155 (n : Nat) : run0 table (0*n+64) (z155.eval n) = some (z156.eval n) :=
  Packed.run_sound table [.steps 64] h155 n

theorem h156 : Packed.run table [.steps 59] z156 = some ⟨z157,0,59⟩ := by decide +kernel
theorem r156 (n : Nat) : run0 table (0*n+59) (z156.eval n) = some (z157.eval n) :=
  Packed.run_sound table [.steps 59] h156 n

theorem h157 : Packed.run table [.left 0 405] z157 = some ⟨z158,405,0⟩ := by decide +kernel
theorem r157 (n : Nat) : run0 table (405*n+0) (z157.eval n) = some (z158.eval n) :=
  Packed.run_sound table [.left 0 405] h157 n

theorem h158 : Packed.run table [.steps 64] z158 = some ⟨z159,0,64⟩ := by decide +kernel
theorem r158 (n : Nat) : run0 table (0*n+64) (z158.eval n) = some (z159.eval n) :=
  Packed.run_sound table [.steps 64] h158 n

theorem h159 : Packed.run table [.steps 64] z159 = some ⟨z160,0,64⟩ := by decide +kernel
theorem r159 (n : Nat) : run0 table (0*n+64) (z159.eval n) = some (z160.eval n) :=
  Packed.run_sound table [.steps 64] h159 n

theorem part144 (n : Nat) : run0 table (1320*n+689) (z144.eval n) = some (z160.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r144 n) (r145 n)) (affineJoin (r146 n) (r147 n))) (affineJoin (affineJoin (r148 n) (r149 n)) (affineJoin (r150 n) (r151 n)))) (affineJoin (affineJoin (affineJoin (r152 n) (r153 n)) (affineJoin (r154 n) (r155 n))) (affineJoin (affineJoin (r156 n) (r157 n)) (affineJoin (r158 n) (r159 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

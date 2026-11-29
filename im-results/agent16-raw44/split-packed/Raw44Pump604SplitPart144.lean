import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h144 : Packed.run table [.steps 23] z144 = some ⟨z145,0,23⟩ := by decide +kernel
theorem r144 (n : Nat) : run0 table (0*n+23) (z144.eval n) = some (z145.eval n) :=
  Packed.run_sound table [.steps 23] h144 n

theorem h145 : Packed.run table [.right 1 50] z145 = some ⟨z146,50,0⟩ := by decide +kernel
theorem r145 (n : Nat) : run0 table (50*n+0) (z145.eval n) = some (z146.eval n) :=
  Packed.run_sound table [.right 1 50] h145 n

theorem h146 : Packed.run table [.steps 50] z146 = some ⟨z147,0,50⟩ := by decide +kernel
theorem r146 (n : Nat) : run0 table (0*n+50) (z146.eval n) = some (z147.eval n) :=
  Packed.run_sound table [.steps 50] h146 n

theorem h147 : Packed.run table [.left 1 90] z147 = some ⟨z148,90,0⟩ := by decide +kernel
theorem r147 (n : Nat) : run0 table (90*n+0) (z147.eval n) = some (z148.eval n) :=
  Packed.run_sound table [.left 1 90] h147 n

theorem h148 : Packed.run table [.steps 33] z148 = some ⟨z149,0,33⟩ := by decide +kernel
theorem r148 (n : Nat) : run0 table (0*n+33) (z148.eval n) = some (z149.eval n) :=
  Packed.run_sound table [.steps 33] h148 n

theorem h149 : Packed.run table [.left 0 266] z149 = some ⟨z150,266,0⟩ := by decide +kernel
theorem r149 (n : Nat) : run0 table (266*n+0) (z149.eval n) = some (z150.eval n) :=
  Packed.run_sound table [.left 0 266] h149 n

theorem h150 : Packed.run table [.steps 64] z150 = some ⟨z151,0,64⟩ := by decide +kernel
theorem r150 (n : Nat) : run0 table (0*n+64) (z150.eval n) = some (z151.eval n) :=
  Packed.run_sound table [.steps 64] h150 n

theorem h151 : Packed.run table [.steps 64] z151 = some ⟨z152,0,64⟩ := by decide +kernel
theorem r151 (n : Nat) : run0 table (0*n+64) (z151.eval n) = some (z152.eval n) :=
  Packed.run_sound table [.steps 64] h151 n

theorem h152 : Packed.run table [.steps 64] z152 = some ⟨z153,0,64⟩ := by decide +kernel
theorem r152 (n : Nat) : run0 table (0*n+64) (z152.eval n) = some (z153.eval n) :=
  Packed.run_sound table [.steps 64] h152 n

theorem h153 : Packed.run table [.steps 17] z153 = some ⟨z154,0,17⟩ := by decide +kernel
theorem r153 (n : Nat) : run0 table (0*n+17) (z153.eval n) = some (z154.eval n) :=
  Packed.run_sound table [.steps 17] h153 n

theorem h154 : Packed.run table [.right 1 182] z154 = some ⟨z155,182,0⟩ := by decide +kernel
theorem r154 (n : Nat) : run0 table (182*n+0) (z154.eval n) = some (z155.eval n) :=
  Packed.run_sound table [.right 1 182] h154 n

theorem h155 : Packed.run table [.steps 23] z155 = some ⟨z156,0,23⟩ := by decide +kernel
theorem r155 (n : Nat) : run0 table (0*n+23) (z155.eval n) = some (z156.eval n) :=
  Packed.run_sound table [.steps 23] h155 n

theorem h156 : Packed.run table [.right 1 50] z156 = some ⟨z157,50,0⟩ := by decide +kernel
theorem r156 (n : Nat) : run0 table (50*n+0) (z156.eval n) = some (z157.eval n) :=
  Packed.run_sound table [.right 1 50] h156 n

theorem h157 : Packed.run table [.steps 64] z157 = some ⟨z158,0,64⟩ := by decide +kernel
theorem r157 (n : Nat) : run0 table (0*n+64) (z157.eval n) = some (z158.eval n) :=
  Packed.run_sound table [.steps 64] h157 n

theorem h158 : Packed.run table [.steps 42] z158 = some ⟨z159,0,42⟩ := by decide +kernel
theorem r158 (n : Nat) : run0 table (0*n+42) (z158.eval n) = some (z159.eval n) :=
  Packed.run_sound table [.steps 42] h158 n

theorem h159 : Packed.run table [.left 1 90] z159 = some ⟨z160,90,0⟩ := by decide +kernel
theorem r159 (n : Nat) : run0 table (90*n+0) (z159.eval n) = some (z160.eval n) :=
  Packed.run_sound table [.left 1 90] h159 n

theorem part144 (n : Nat) : run0 table (728*n+444) (z144.eval n) = some (z160.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r144 n) (r145 n)) (affineJoin (r146 n) (r147 n))) (affineJoin (affineJoin (r148 n) (r149 n)) (affineJoin (r150 n) (r151 n)))) (affineJoin (affineJoin (affineJoin (r152 n) (r153 n)) (affineJoin (r154 n) (r155 n))) (affineJoin (affineJoin (r156 n) (r157 n)) (affineJoin (r158 n) (r159 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

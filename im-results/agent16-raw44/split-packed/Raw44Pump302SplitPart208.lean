import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h208 : Packed.run table [.steps 64] z208 = some ⟨z209,0,64⟩ := by decide +kernel
theorem r208 (n : Nat) : run0 table (0*n+64) (z208.eval n) = some (z209.eval n) :=
  Packed.run_sound table [.steps 64] h208 n

theorem h209 : Packed.run table [.steps 64] z209 = some ⟨z210,0,64⟩ := by decide +kernel
theorem r209 (n : Nat) : run0 table (0*n+64) (z209.eval n) = some (z210.eval n) :=
  Packed.run_sound table [.steps 64] h209 n

theorem h210 : Packed.run table [.steps 64] z210 = some ⟨z211,0,64⟩ := by decide +kernel
theorem r210 (n : Nat) : run0 table (0*n+64) (z210.eval n) = some (z211.eval n) :=
  Packed.run_sound table [.steps 64] h210 n

theorem h211 : Packed.run table [.steps 58] z211 = some ⟨z212,0,58⟩ := by decide +kernel
theorem r211 (n : Nat) : run0 table (0*n+58) (z211.eval n) = some (z212.eval n) :=
  Packed.run_sound table [.steps 58] h211 n

theorem h212 : Packed.run table [.steps 21] z212 = some ⟨z213,0,21⟩ := by decide +kernel
theorem r212 (n : Nat) : run0 table (0*n+21) (z212.eval n) = some (z213.eval n) :=
  Packed.run_sound table [.steps 21] h212 n

theorem h213 : Packed.run table [.left 0 405] z213 = some ⟨z214,405,0⟩ := by decide +kernel
theorem r213 (n : Nat) : run0 table (405*n+0) (z213.eval n) = some (z214.eval n) :=
  Packed.run_sound table [.left 0 405] h213 n

theorem h214 : Packed.run table [.steps 64] z214 = some ⟨z215,0,64⟩ := by decide +kernel
theorem r214 (n : Nat) : run0 table (0*n+64) (z214.eval n) = some (z215.eval n) :=
  Packed.run_sound table [.steps 64] h214 n

theorem h215 : Packed.run table [.steps 64] z215 = some ⟨z216,0,64⟩ := by decide +kernel
theorem r215 (n : Nat) : run0 table (0*n+64) (z215.eval n) = some (z216.eval n) :=
  Packed.run_sound table [.steps 64] h215 n

theorem h216 : Packed.run table [.steps 37] z216 = some ⟨z217,0,37⟩ := by decide +kernel
theorem r216 (n : Nat) : run0 table (0*n+37) (z216.eval n) = some (z217.eval n) :=
  Packed.run_sound table [.steps 37] h216 n

theorem h217 : Packed.run table [.right 1 255] z217 = some ⟨z218,255,0⟩ := by decide +kernel
theorem r217 (n : Nat) : run0 table (255*n+0) (z217.eval n) = some (z218.eval n) :=
  Packed.run_sound table [.right 1 255] h217 n

theorem h218 : Packed.run table [.steps 64] z218 = some ⟨z219,0,64⟩ := by decide +kernel
theorem r218 (n : Nat) : run0 table (0*n+64) (z218.eval n) = some (z219.eval n) :=
  Packed.run_sound table [.steps 64] h218 n

theorem h219 : Packed.run table [.steps 64] z219 = some ⟨z220,0,64⟩ := by decide +kernel
theorem r219 (n : Nat) : run0 table (0*n+64) (z219.eval n) = some (z220.eval n) :=
  Packed.run_sound table [.steps 64] h219 n

theorem h220 : Packed.run table [.steps 64] z220 = some ⟨z221,0,64⟩ := by decide +kernel
theorem r220 (n : Nat) : run0 table (0*n+64) (z220.eval n) = some (z221.eval n) :=
  Packed.run_sound table [.steps 64] h220 n

theorem h221 : Packed.run table [.steps 58] z221 = some ⟨z222,0,58⟩ := by decide +kernel
theorem r221 (n : Nat) : run0 table (0*n+58) (z221.eval n) = some (z222.eval n) :=
  Packed.run_sound table [.steps 58] h221 n

theorem h222 : Packed.run table [.steps 64] z222 = some ⟨z223,0,64⟩ := by decide +kernel
theorem r222 (n : Nat) : run0 table (0*n+64) (z222.eval n) = some (z223.eval n) :=
  Packed.run_sound table [.steps 64] h222 n

theorem h223 : Packed.run table [.steps 38] z223 = some ⟨z224,0,38⟩ := by decide +kernel
theorem r223 (n : Nat) : run0 table (0*n+38) (z223.eval n) = some (z224.eval n) :=
  Packed.run_sound table [.steps 38] h223 n

theorem part208 (n : Nat) : run0 table (660*n+788) (z208.eval n) = some (z224.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r208 n) (r209 n)) (affineJoin (r210 n) (r211 n))) (affineJoin (affineJoin (r212 n) (r213 n)) (affineJoin (r214 n) (r215 n)))) (affineJoin (affineJoin (affineJoin (r216 n) (r217 n)) (affineJoin (r218 n) (r219 n))) (affineJoin (affineJoin (r220 n) (r221 n)) (affineJoin (r222 n) (r223 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

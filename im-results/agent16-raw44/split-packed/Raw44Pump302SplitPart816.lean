import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h816 : Packed.run table [.steps 21] z816 = some ⟨z817,0,21⟩ := by decide +kernel
theorem r816 (n : Nat) : run0 table (0*n+21) (z816.eval n) = some (z817.eval n) :=
  Packed.run_sound table [.steps 21] h816 n

theorem h817 : Packed.run table [.left 0 405] z817 = some ⟨z818,405,0⟩ := by decide +kernel
theorem r817 (n : Nat) : run0 table (405*n+0) (z817.eval n) = some (z818.eval n) :=
  Packed.run_sound table [.left 0 405] h817 n

theorem h818 : Packed.run table [.steps 64] z818 = some ⟨z819,0,64⟩ := by decide +kernel
theorem r818 (n : Nat) : run0 table (0*n+64) (z818.eval n) = some (z819.eval n) :=
  Packed.run_sound table [.steps 64] h818 n

theorem h819 : Packed.run table [.steps 64] z819 = some ⟨z820,0,64⟩ := by decide +kernel
theorem r819 (n : Nat) : run0 table (0*n+64) (z819.eval n) = some (z820.eval n) :=
  Packed.run_sound table [.steps 64] h819 n

theorem h820 : Packed.run table [.steps 37] z820 = some ⟨z821,0,37⟩ := by decide +kernel
theorem r820 (n : Nat) : run0 table (0*n+37) (z820.eval n) = some (z821.eval n) :=
  Packed.run_sound table [.steps 37] h820 n

theorem h821 : Packed.run table [.right 1 255] z821 = some ⟨z822,255,0⟩ := by decide +kernel
theorem r821 (n : Nat) : run0 table (255*n+0) (z821.eval n) = some (z822.eval n) :=
  Packed.run_sound table [.right 1 255] h821 n

theorem h822 : Packed.run table [.steps 64] z822 = some ⟨z823,0,64⟩ := by decide +kernel
theorem r822 (n : Nat) : run0 table (0*n+64) (z822.eval n) = some (z823.eval n) :=
  Packed.run_sound table [.steps 64] h822 n

theorem h823 : Packed.run table [.steps 64] z823 = some ⟨z824,0,64⟩ := by decide +kernel
theorem r823 (n : Nat) : run0 table (0*n+64) (z823.eval n) = some (z824.eval n) :=
  Packed.run_sound table [.steps 64] h823 n

theorem h824 : Packed.run table [.steps 64] z824 = some ⟨z825,0,64⟩ := by decide +kernel
theorem r824 (n : Nat) : run0 table (0*n+64) (z824.eval n) = some (z825.eval n) :=
  Packed.run_sound table [.steps 64] h824 n

theorem h825 : Packed.run table [.steps 58] z825 = some ⟨z826,0,58⟩ := by decide +kernel
theorem r825 (n : Nat) : run0 table (0*n+58) (z825.eval n) = some (z826.eval n) :=
  Packed.run_sound table [.steps 58] h825 n

theorem h826 : Packed.run table [.steps 64] z826 = some ⟨z827,0,64⟩ := by decide +kernel
theorem r826 (n : Nat) : run0 table (0*n+64) (z826.eval n) = some (z827.eval n) :=
  Packed.run_sound table [.steps 64] h826 n

theorem h827 : Packed.run table [.steps 64] z827 = some ⟨z828,0,64⟩ := by decide +kernel
theorem r827 (n : Nat) : run0 table (0*n+64) (z827.eval n) = some (z828.eval n) :=
  Packed.run_sound table [.steps 64] h827 n

theorem h828 : Packed.run table [.steps 64] z828 = some ⟨z829,0,64⟩ := by decide +kernel
theorem r828 (n : Nat) : run0 table (0*n+64) (z828.eval n) = some (z829.eval n) :=
  Packed.run_sound table [.steps 64] h828 n

theorem h829 : Packed.run table [.steps 58] z829 = some ⟨z830,0,58⟩ := by decide +kernel
theorem r829 (n : Nat) : run0 table (0*n+58) (z829.eval n) = some (z830.eval n) :=
  Packed.run_sound table [.steps 58] h829 n

theorem h830 : Packed.run table [.steps 64] z830 = some ⟨z831,0,64⟩ := by decide +kernel
theorem r830 (n : Nat) : run0 table (0*n+64) (z830.eval n) = some (z831.eval n) :=
  Packed.run_sound table [.steps 64] h830 n

theorem h831 : Packed.run table [.steps 64] z831 = some ⟨z832,0,64⟩ := by decide +kernel
theorem r831 (n : Nat) : run0 table (0*n+64) (z831.eval n) = some (z832.eval n) :=
  Packed.run_sound table [.steps 64] h831 n

theorem part816 (n : Nat) : run0 table (660*n+814) (z816.eval n) = some (z832.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r816 n) (r817 n)) (affineJoin (r818 n) (r819 n))) (affineJoin (affineJoin (r820 n) (r821 n)) (affineJoin (r822 n) (r823 n)))) (affineJoin (affineJoin (affineJoin (r824 n) (r825 n)) (affineJoin (r826 n) (r827 n))) (affineJoin (affineJoin (r828 n) (r829 n)) (affineJoin (r830 n) (r831 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

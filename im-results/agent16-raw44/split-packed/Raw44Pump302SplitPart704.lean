import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h704 : Packed.run table [.steps 58] z704 = some ⟨z705,0,58⟩ := by decide +kernel
theorem r704 (n : Nat) : run0 table (0*n+58) (z704.eval n) = some (z705.eval n) :=
  Packed.run_sound table [.steps 58] h704 n

theorem h705 : Packed.run table [.steps 64] z705 = some ⟨z706,0,64⟩ := by decide +kernel
theorem r705 (n : Nat) : run0 table (0*n+64) (z705.eval n) = some (z706.eval n) :=
  Packed.run_sound table [.steps 64] h705 n

theorem h706 : Packed.run table [.steps 38] z706 = some ⟨z707,0,38⟩ := by decide +kernel
theorem r706 (n : Nat) : run0 table (0*n+38) (z706.eval n) = some (z707.eval n) :=
  Packed.run_sound table [.steps 38] h706 n

theorem h707 : Packed.run table [.left 0 405] z707 = some ⟨z708,405,0⟩ := by decide +kernel
theorem r707 (n : Nat) : run0 table (405*n+0) (z707.eval n) = some (z708.eval n) :=
  Packed.run_sound table [.left 0 405] h707 n

theorem h708 : Packed.run table [.steps 64] z708 = some ⟨z709,0,64⟩ := by decide +kernel
theorem r708 (n : Nat) : run0 table (0*n+64) (z708.eval n) = some (z709.eval n) :=
  Packed.run_sound table [.steps 64] h708 n

theorem h709 : Packed.run table [.steps 64] z709 = some ⟨z710,0,64⟩ := by decide +kernel
theorem r709 (n : Nat) : run0 table (0*n+64) (z709.eval n) = some (z710.eval n) :=
  Packed.run_sound table [.steps 64] h709 n

theorem h710 : Packed.run table [.steps 35] z710 = some ⟨z711,0,35⟩ := by decide +kernel
theorem r710 (n : Nat) : run0 table (0*n+35) (z710.eval n) = some (z711.eval n) :=
  Packed.run_sound table [.steps 35] h710 n

theorem h711 : Packed.run table [.right 2 255] z711 = some ⟨z712,255,0⟩ := by decide +kernel
theorem r711 (n : Nat) : run0 table (255*n+0) (z711.eval n) = some (z712.eval n) :=
  Packed.run_sound table [.right 2 255] h711 n

theorem h712 : Packed.run table [.steps 64] z712 = some ⟨z713,0,64⟩ := by decide +kernel
theorem r712 (n : Nat) : run0 table (0*n+64) (z712.eval n) = some (z713.eval n) :=
  Packed.run_sound table [.steps 64] h712 n

theorem h713 : Packed.run table [.steps 64] z713 = some ⟨z714,0,64⟩ := by decide +kernel
theorem r713 (n : Nat) : run0 table (0*n+64) (z713.eval n) = some (z714.eval n) :=
  Packed.run_sound table [.steps 64] h713 n

theorem h714 : Packed.run table [.steps 64] z714 = some ⟨z715,0,64⟩ := by decide +kernel
theorem r714 (n : Nat) : run0 table (0*n+64) (z714.eval n) = some (z715.eval n) :=
  Packed.run_sound table [.steps 64] h714 n

theorem h715 : Packed.run table [.steps 58] z715 = some ⟨z716,0,58⟩ := by decide +kernel
theorem r715 (n : Nat) : run0 table (0*n+58) (z715.eval n) = some (z716.eval n) :=
  Packed.run_sound table [.steps 58] h715 n

theorem h716 : Packed.run table [.steps 64] z716 = some ⟨z717,0,64⟩ := by decide +kernel
theorem r716 (n : Nat) : run0 table (0*n+64) (z716.eval n) = some (z717.eval n) :=
  Packed.run_sound table [.steps 64] h716 n

theorem h717 : Packed.run table [.steps 64] z717 = some ⟨z718,0,64⟩ := by decide +kernel
theorem r717 (n : Nat) : run0 table (0*n+64) (z717.eval n) = some (z718.eval n) :=
  Packed.run_sound table [.steps 64] h717 n

theorem h718 : Packed.run table [.steps 64] z718 = some ⟨z719,0,64⟩ := by decide +kernel
theorem r718 (n : Nat) : run0 table (0*n+64) (z718.eval n) = some (z719.eval n) :=
  Packed.run_sound table [.steps 64] h718 n

theorem h719 : Packed.run table [.steps 58] z719 = some ⟨z720,0,58⟩ := by decide +kernel
theorem r719 (n : Nat) : run0 table (0*n+58) (z719.eval n) = some (z720.eval n) :=
  Packed.run_sound table [.steps 58] h719 n

theorem part704 (n : Nat) : run0 table (660*n+823) (z704.eval n) = some (z720.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r704 n) (r705 n)) (affineJoin (r706 n) (r707 n))) (affineJoin (affineJoin (r708 n) (r709 n)) (affineJoin (r710 n) (r711 n)))) (affineJoin (affineJoin (affineJoin (r712 n) (r713 n)) (affineJoin (r714 n) (r715 n))) (affineJoin (affineJoin (r716 n) (r717 n)) (affineJoin (r718 n) (r719 n)))))

end BB6Coverage.Agent16.Raw44Pump302Split

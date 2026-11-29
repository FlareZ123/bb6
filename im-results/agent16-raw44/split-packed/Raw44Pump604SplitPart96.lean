import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h96 : Packed.run table [.steps 64] z96 = some ⟨z97,0,64⟩ := by decide +kernel
theorem r96 (n : Nat) : run0 table (0*n+64) (z96.eval n) = some (z97.eval n) :=
  Packed.run_sound table [.steps 64] h96 n

theorem h97 : Packed.run table [.steps 64] z97 = some ⟨z98,0,64⟩ := by decide +kernel
theorem r97 (n : Nat) : run0 table (0*n+64) (z97.eval n) = some (z98.eval n) :=
  Packed.run_sound table [.steps 64] h97 n

theorem h98 : Packed.run table [.steps 17] z98 = some ⟨z99,0,17⟩ := by decide +kernel
theorem r98 (n : Nat) : run0 table (0*n+17) (z98.eval n) = some (z99.eval n) :=
  Packed.run_sound table [.steps 17] h98 n

theorem h99 : Packed.run table [.right 1 182] z99 = some ⟨z100,182,0⟩ := by decide +kernel
theorem r99 (n : Nat) : run0 table (182*n+0) (z99.eval n) = some (z100.eval n) :=
  Packed.run_sound table [.right 1 182] h99 n

theorem h100 : Packed.run table [.steps 23] z100 = some ⟨z101,0,23⟩ := by decide +kernel
theorem r100 (n : Nat) : run0 table (0*n+23) (z100.eval n) = some (z101.eval n) :=
  Packed.run_sound table [.steps 23] h100 n

theorem h101 : Packed.run table [.right 1 50] z101 = some ⟨z102,50,0⟩ := by decide +kernel
theorem r101 (n : Nat) : run0 table (50*n+0) (z101.eval n) = some (z102.eval n) :=
  Packed.run_sound table [.right 1 50] h101 n

theorem h102 : Packed.run table [.steps 46] z102 = some ⟨z103,0,46⟩ := by decide +kernel
theorem r102 (n : Nat) : run0 table (0*n+46) (z102.eval n) = some (z103.eval n) :=
  Packed.run_sound table [.steps 46] h102 n

theorem h103 : Packed.run table [.left 1 90] z103 = some ⟨z104,90,0⟩ := by decide +kernel
theorem r103 (n : Nat) : run0 table (90*n+0) (z103.eval n) = some (z104.eval n) :=
  Packed.run_sound table [.left 1 90] h103 n

theorem h104 : Packed.run table [.steps 33] z104 = some ⟨z105,0,33⟩ := by decide +kernel
theorem r104 (n : Nat) : run0 table (0*n+33) (z104.eval n) = some (z105.eval n) :=
  Packed.run_sound table [.steps 33] h104 n

theorem h105 : Packed.run table [.left 0 266] z105 = some ⟨z106,266,0⟩ := by decide +kernel
theorem r105 (n : Nat) : run0 table (266*n+0) (z105.eval n) = some (z106.eval n) :=
  Packed.run_sound table [.left 0 266] h105 n

theorem h106 : Packed.run table [.steps 64] z106 = some ⟨z107,0,64⟩ := by decide +kernel
theorem r106 (n : Nat) : run0 table (0*n+64) (z106.eval n) = some (z107.eval n) :=
  Packed.run_sound table [.steps 64] h106 n

theorem h107 : Packed.run table [.steps 64] z107 = some ⟨z108,0,64⟩ := by decide +kernel
theorem r107 (n : Nat) : run0 table (0*n+64) (z107.eval n) = some (z108.eval n) :=
  Packed.run_sound table [.steps 64] h107 n

theorem h108 : Packed.run table [.steps 64] z108 = some ⟨z109,0,64⟩ := by decide +kernel
theorem r108 (n : Nat) : run0 table (0*n+64) (z108.eval n) = some (z109.eval n) :=
  Packed.run_sound table [.steps 64] h108 n

theorem h109 : Packed.run table [.steps 31] z109 = some ⟨z110,0,31⟩ := by decide +kernel
theorem r109 (n : Nat) : run0 table (0*n+31) (z109.eval n) = some (z110.eval n) :=
  Packed.run_sound table [.steps 31] h109 n

theorem h110 : Packed.run table [.right 1 182] z110 = some ⟨z111,182,0⟩ := by decide +kernel
theorem r110 (n : Nat) : run0 table (182*n+0) (z110.eval n) = some (z111.eval n) :=
  Packed.run_sound table [.right 1 182] h110 n

theorem h111 : Packed.run table [.steps 23] z111 = some ⟨z112,0,23⟩ := by decide +kernel
theorem r111 (n : Nat) : run0 table (0*n+23) (z111.eval n) = some (z112.eval n) :=
  Packed.run_sound table [.steps 23] h111 n

theorem part96 (n : Nat) : run0 table (770*n+493) (z96.eval n) = some (z112.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r96 n) (r97 n)) (affineJoin (r98 n) (r99 n))) (affineJoin (affineJoin (r100 n) (r101 n)) (affineJoin (r102 n) (r103 n)))) (affineJoin (affineJoin (affineJoin (r104 n) (r105 n)) (affineJoin (r106 n) (r107 n))) (affineJoin (affineJoin (r108 n) (r109 n)) (affineJoin (r110 n) (r111 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

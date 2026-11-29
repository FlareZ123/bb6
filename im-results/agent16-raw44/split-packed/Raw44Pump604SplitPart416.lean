import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h416 : Packed.run table [.steps 64] z416 = some ⟨z417,0,64⟩ := by decide +kernel
theorem r416 (n : Nat) : run0 table (0*n+64) (z416.eval n) = some (z417.eval n) :=
  Packed.run_sound table [.steps 64] h416 n

theorem h417 : Packed.run table [.steps 58] z417 = some ⟨z418,0,58⟩ := by decide +kernel
theorem r417 (n : Nat) : run0 table (0*n+58) (z417.eval n) = some (z418.eval n) :=
  Packed.run_sound table [.steps 58] h417 n

theorem h418 : Packed.run table [.steps 64] z418 = some ⟨z419,0,64⟩ := by decide +kernel
theorem r418 (n : Nat) : run0 table (0*n+64) (z418.eval n) = some (z419.eval n) :=
  Packed.run_sound table [.steps 64] h418 n

theorem h419 : Packed.run table [.steps 64] z419 = some ⟨z420,0,64⟩ := by decide +kernel
theorem r419 (n : Nat) : run0 table (0*n+64) (z419.eval n) = some (z420.eval n) :=
  Packed.run_sound table [.steps 64] h419 n

theorem h420 : Packed.run table [.steps 64] z420 = some ⟨z421,0,64⟩ := by decide +kernel
theorem r420 (n : Nat) : run0 table (0*n+64) (z420.eval n) = some (z421.eval n) :=
  Packed.run_sound table [.steps 64] h420 n

theorem h421 : Packed.run table [.steps 58] z421 = some ⟨z422,0,58⟩ := by decide +kernel
theorem r421 (n : Nat) : run0 table (0*n+58) (z421.eval n) = some (z422.eval n) :=
  Packed.run_sound table [.steps 58] h421 n

theorem h422 : Packed.run table [.steps 61] z422 = some ⟨z423,0,61⟩ := by decide +kernel
theorem r422 (n : Nat) : run0 table (0*n+61) (z422.eval n) = some (z423.eval n) :=
  Packed.run_sound table [.steps 61] h422 n

theorem h423 : Packed.run table [.right 1 182] z423 = some ⟨z424,182,0⟩ := by decide +kernel
theorem r423 (n : Nat) : run0 table (182*n+0) (z423.eval n) = some (z424.eval n) :=
  Packed.run_sound table [.right 1 182] h423 n

theorem h424 : Packed.run table [.steps 23] z424 = some ⟨z425,0,23⟩ := by decide +kernel
theorem r424 (n : Nat) : run0 table (0*n+23) (z424.eval n) = some (z425.eval n) :=
  Packed.run_sound table [.steps 23] h424 n

theorem h425 : Packed.run table [.right 1 50] z425 = some ⟨z426,50,0⟩ := by decide +kernel
theorem r425 (n : Nat) : run0 table (50*n+0) (z425.eval n) = some (z426.eval n) :=
  Packed.run_sound table [.right 1 50] h425 n

theorem h426 : Packed.run table [.steps 64] z426 = some ⟨z427,0,64⟩ := by decide +kernel
theorem r426 (n : Nat) : run0 table (0*n+64) (z426.eval n) = some (z427.eval n) :=
  Packed.run_sound table [.steps 64] h426 n

theorem h427 : Packed.run table [.steps 24] z427 = some ⟨z428,0,24⟩ := by decide +kernel
theorem r427 (n : Nat) : run0 table (0*n+24) (z427.eval n) = some (z428.eval n) :=
  Packed.run_sound table [.steps 24] h427 n

theorem h428 : Packed.run table [.left 1 90] z428 = some ⟨z429,90,0⟩ := by decide +kernel
theorem r428 (n : Nat) : run0 table (90*n+0) (z428.eval n) = some (z429.eval n) :=
  Packed.run_sound table [.left 1 90] h428 n

theorem h429 : Packed.run table [.steps 33] z429 = some ⟨z430,0,33⟩ := by decide +kernel
theorem r429 (n : Nat) : run0 table (0*n+33) (z429.eval n) = some (z430.eval n) :=
  Packed.run_sound table [.steps 33] h429 n

theorem h430 : Packed.run table [.left 0 266] z430 = some ⟨z431,266,0⟩ := by decide +kernel
theorem r430 (n : Nat) : run0 table (266*n+0) (z430.eval n) = some (z431.eval n) :=
  Packed.run_sound table [.left 0 266] h430 n

theorem h431 : Packed.run table [.steps 64] z431 = some ⟨z432,0,64⟩ := by decide +kernel
theorem r431 (n : Nat) : run0 table (0*n+64) (z431.eval n) = some (z432.eval n) :=
  Packed.run_sound table [.steps 64] h431 n

theorem part416 (n : Nat) : run0 table (588*n+641) (z416.eval n) = some (z432.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r416 n) (r417 n)) (affineJoin (r418 n) (r419 n))) (affineJoin (affineJoin (r420 n) (r421 n)) (affineJoin (r422 n) (r423 n)))) (affineJoin (affineJoin (affineJoin (r424 n) (r425 n)) (affineJoin (r426 n) (r427 n))) (affineJoin (affineJoin (r428 n) (r429 n)) (affineJoin (r430 n) (r431 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

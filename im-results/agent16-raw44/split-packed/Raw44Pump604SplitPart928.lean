import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h928 : Packed.run table [.steps 64] z928 = some ⟨z929,0,64⟩ := by decide +kernel
theorem r928 (n : Nat) : run0 table (0*n+64) (z928.eval n) = some (z929.eval n) :=
  Packed.run_sound table [.steps 64] h928 n

theorem h929 : Packed.run table [.steps 64] z929 = some ⟨z930,0,64⟩ := by decide +kernel
theorem r929 (n : Nat) : run0 table (0*n+64) (z929.eval n) = some (z930.eval n) :=
  Packed.run_sound table [.steps 64] h929 n

theorem h930 : Packed.run table [.steps 64] z930 = some ⟨z931,0,64⟩ := by decide +kernel
theorem r930 (n : Nat) : run0 table (0*n+64) (z930.eval n) = some (z931.eval n) :=
  Packed.run_sound table [.steps 64] h930 n

theorem h931 : Packed.run table [.steps 58] z931 = some ⟨z932,0,58⟩ := by decide +kernel
theorem r931 (n : Nat) : run0 table (0*n+58) (z931.eval n) = some (z932.eval n) :=
  Packed.run_sound table [.steps 58] h931 n

theorem h932 : Packed.run table [.steps 43] z932 = some ⟨z933,0,43⟩ := by decide +kernel
theorem r932 (n : Nat) : run0 table (0*n+43) (z932.eval n) = some (z933.eval n) :=
  Packed.run_sound table [.steps 43] h932 n

theorem h933 : Packed.run table [.right 1 182] z933 = some ⟨z934,182,0⟩ := by decide +kernel
theorem r933 (n : Nat) : run0 table (182*n+0) (z933.eval n) = some (z934.eval n) :=
  Packed.run_sound table [.right 1 182] h933 n

theorem h934 : Packed.run table [.steps 23] z934 = some ⟨z935,0,23⟩ := by decide +kernel
theorem r934 (n : Nat) : run0 table (0*n+23) (z934.eval n) = some (z935.eval n) :=
  Packed.run_sound table [.steps 23] h934 n

theorem h935 : Packed.run table [.right 1 50] z935 = some ⟨z936,50,0⟩ := by decide +kernel
theorem r935 (n : Nat) : run0 table (50*n+0) (z935.eval n) = some (z936.eval n) :=
  Packed.run_sound table [.right 1 50] h935 n

theorem h936 : Packed.run table [.steps 64] z936 = some ⟨z937,0,64⟩ := by decide +kernel
theorem r936 (n : Nat) : run0 table (0*n+64) (z936.eval n) = some (z937.eval n) :=
  Packed.run_sound table [.steps 64] h936 n

theorem h937 : Packed.run table [.steps 64] z937 = some ⟨z938,0,64⟩ := by decide +kernel
theorem r937 (n : Nat) : run0 table (0*n+64) (z937.eval n) = some (z938.eval n) :=
  Packed.run_sound table [.steps 64] h937 n

theorem h938 : Packed.run table [.steps 16] z938 = some ⟨z939,0,16⟩ := by decide +kernel
theorem r938 (n : Nat) : run0 table (0*n+16) (z938.eval n) = some (z939.eval n) :=
  Packed.run_sound table [.steps 16] h938 n

theorem h939 : Packed.run table [.left 1 90] z939 = some ⟨z940,90,0⟩ := by decide +kernel
theorem r939 (n : Nat) : run0 table (90*n+0) (z939.eval n) = some (z940.eval n) :=
  Packed.run_sound table [.left 1 90] h939 n

theorem h940 : Packed.run table [.steps 33] z940 = some ⟨z941,0,33⟩ := by decide +kernel
theorem r940 (n : Nat) : run0 table (0*n+33) (z940.eval n) = some (z941.eval n) :=
  Packed.run_sound table [.steps 33] h940 n

theorem h941 : Packed.run table [.left 0 266] z941 = some ⟨z942,266,0⟩ := by decide +kernel
theorem r941 (n : Nat) : run0 table (266*n+0) (z941.eval n) = some (z942.eval n) :=
  Packed.run_sound table [.left 0 266] h941 n

theorem h942 : Packed.run table [.steps 64] z942 = some ⟨z943,0,64⟩ := by decide +kernel
theorem r942 (n : Nat) : run0 table (0*n+64) (z942.eval n) = some (z943.eval n) :=
  Packed.run_sound table [.steps 64] h942 n

theorem h943 : Packed.run table [.steps 64] z943 = some ⟨z944,0,64⟩ := by decide +kernel
theorem r943 (n : Nat) : run0 table (0*n+64) (z943.eval n) = some (z944.eval n) :=
  Packed.run_sound table [.steps 64] h943 n

theorem part928 (n : Nat) : run0 table (588*n+621) (z928.eval n) = some (z944.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r928 n) (r929 n)) (affineJoin (r930 n) (r931 n))) (affineJoin (affineJoin (r932 n) (r933 n)) (affineJoin (r934 n) (r935 n)))) (affineJoin (affineJoin (affineJoin (r936 n) (r937 n)) (affineJoin (r938 n) (r939 n))) (affineJoin (affineJoin (r940 n) (r941 n)) (affineJoin (r942 n) (r943 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

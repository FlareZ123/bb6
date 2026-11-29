import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h912 : Packed.run table [.steps 64] z912 = some ⟨z913,0,64⟩ := by decide +kernel
theorem r912 (n : Nat) : run0 table (0*n+64) (z912.eval n) = some (z913.eval n) :=
  Packed.run_sound table [.steps 64] h912 n

theorem h913 : Packed.run table [.steps 58] z913 = some ⟨z914,0,58⟩ := by decide +kernel
theorem r913 (n : Nat) : run0 table (0*n+58) (z913.eval n) = some (z914.eval n) :=
  Packed.run_sound table [.steps 58] h913 n

theorem h914 : Packed.run table [.steps 29] z914 = some ⟨z915,0,29⟩ := by decide +kernel
theorem r914 (n : Nat) : run0 table (0*n+29) (z914.eval n) = some (z915.eval n) :=
  Packed.run_sound table [.steps 29] h914 n

theorem h915 : Packed.run table [.right 1 182] z915 = some ⟨z916,182,0⟩ := by decide +kernel
theorem r915 (n : Nat) : run0 table (182*n+0) (z915.eval n) = some (z916.eval n) :=
  Packed.run_sound table [.right 1 182] h915 n

theorem h916 : Packed.run table [.steps 23] z916 = some ⟨z917,0,23⟩ := by decide +kernel
theorem r916 (n : Nat) : run0 table (0*n+23) (z916.eval n) = some (z917.eval n) :=
  Packed.run_sound table [.steps 23] h916 n

theorem h917 : Packed.run table [.right 1 50] z917 = some ⟨z918,50,0⟩ := by decide +kernel
theorem r917 (n : Nat) : run0 table (50*n+0) (z917.eval n) = some (z918.eval n) :=
  Packed.run_sound table [.right 1 50] h917 n

theorem h918 : Packed.run table [.steps 64] z918 = some ⟨z919,0,64⟩ := by decide +kernel
theorem r918 (n : Nat) : run0 table (0*n+64) (z918.eval n) = some (z919.eval n) :=
  Packed.run_sound table [.steps 64] h918 n

theorem h919 : Packed.run table [.steps 64] z919 = some ⟨z920,0,64⟩ := by decide +kernel
theorem r919 (n : Nat) : run0 table (0*n+64) (z919.eval n) = some (z920.eval n) :=
  Packed.run_sound table [.steps 64] h919 n

theorem h920 : Packed.run table [.steps 16] z920 = some ⟨z921,0,16⟩ := by decide +kernel
theorem r920 (n : Nat) : run0 table (0*n+16) (z920.eval n) = some (z921.eval n) :=
  Packed.run_sound table [.steps 16] h920 n

theorem h921 : Packed.run table [.left 1 90] z921 = some ⟨z922,90,0⟩ := by decide +kernel
theorem r921 (n : Nat) : run0 table (90*n+0) (z921.eval n) = some (z922.eval n) :=
  Packed.run_sound table [.left 1 90] h921 n

theorem h922 : Packed.run table [.steps 33] z922 = some ⟨z923,0,33⟩ := by decide +kernel
theorem r922 (n : Nat) : run0 table (0*n+33) (z922.eval n) = some (z923.eval n) :=
  Packed.run_sound table [.steps 33] h922 n

theorem h923 : Packed.run table [.left 0 266] z923 = some ⟨z924,266,0⟩ := by decide +kernel
theorem r923 (n : Nat) : run0 table (266*n+0) (z923.eval n) = some (z924.eval n) :=
  Packed.run_sound table [.left 0 266] h923 n

theorem h924 : Packed.run table [.steps 64] z924 = some ⟨z925,0,64⟩ := by decide +kernel
theorem r924 (n : Nat) : run0 table (0*n+64) (z924.eval n) = some (z925.eval n) :=
  Packed.run_sound table [.steps 64] h924 n

theorem h925 : Packed.run table [.steps 64] z925 = some ⟨z926,0,64⟩ := by decide +kernel
theorem r925 (n : Nat) : run0 table (0*n+64) (z925.eval n) = some (z926.eval n) :=
  Packed.run_sound table [.steps 64] h925 n

theorem h926 : Packed.run table [.steps 64] z926 = some ⟨z927,0,64⟩ := by decide +kernel
theorem r926 (n : Nat) : run0 table (0*n+64) (z926.eval n) = some (z927.eval n) :=
  Packed.run_sound table [.steps 64] h926 n

theorem h927 : Packed.run table [.steps 58] z927 = some ⟨z928,0,58⟩ := by decide +kernel
theorem r927 (n : Nat) : run0 table (0*n+58) (z927.eval n) = some (z928.eval n) :=
  Packed.run_sound table [.steps 58] h927 n

theorem part912 (n : Nat) : run0 table (588*n+601) (z912.eval n) = some (z928.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r912 n) (r913 n)) (affineJoin (r914 n) (r915 n))) (affineJoin (affineJoin (r916 n) (r917 n)) (affineJoin (r918 n) (r919 n)))) (affineJoin (affineJoin (affineJoin (r920 n) (r921 n)) (affineJoin (r922 n) (r923 n))) (affineJoin (affineJoin (r924 n) (r925 n)) (affineJoin (r926 n) (r927 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

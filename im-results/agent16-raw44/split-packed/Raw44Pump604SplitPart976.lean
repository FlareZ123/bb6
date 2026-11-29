import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h976 : Packed.run table [.steps 64] z976 = some ⟨z977,0,64⟩ := by decide +kernel
theorem r976 (n : Nat) : run0 table (0*n+64) (z976.eval n) = some (z977.eval n) :=
  Packed.run_sound table [.steps 64] h976 n

theorem h977 : Packed.run table [.steps 64] z977 = some ⟨z978,0,64⟩ := by decide +kernel
theorem r977 (n : Nat) : run0 table (0*n+64) (z977.eval n) = some (z978.eval n) :=
  Packed.run_sound table [.steps 64] h977 n

theorem h978 : Packed.run table [.steps 64] z978 = some ⟨z979,0,64⟩ := by decide +kernel
theorem r978 (n : Nat) : run0 table (0*n+64) (z978.eval n) = some (z979.eval n) :=
  Packed.run_sound table [.steps 64] h978 n

theorem h979 : Packed.run table [.steps 58] z979 = some ⟨z980,0,58⟩ := by decide +kernel
theorem r979 (n : Nat) : run0 table (0*n+58) (z979.eval n) = some (z980.eval n) :=
  Packed.run_sound table [.steps 58] h979 n

theorem h980 : Packed.run table [.steps 64] z980 = some ⟨z981,0,64⟩ := by decide +kernel
theorem r980 (n : Nat) : run0 table (0*n+64) (z980.eval n) = some (z981.eval n) :=
  Packed.run_sound table [.steps 64] h980 n

theorem h981 : Packed.run table [.steps 5] z981 = some ⟨z982,0,5⟩ := by decide +kernel
theorem r981 (n : Nat) : run0 table (0*n+5) (z981.eval n) = some (z982.eval n) :=
  Packed.run_sound table [.steps 5] h981 n

theorem h982 : Packed.run table [.right 1 182] z982 = some ⟨z983,182,0⟩ := by decide +kernel
theorem r982 (n : Nat) : run0 table (182*n+0) (z982.eval n) = some (z983.eval n) :=
  Packed.run_sound table [.right 1 182] h982 n

theorem h983 : Packed.run table [.steps 23] z983 = some ⟨z984,0,23⟩ := by decide +kernel
theorem r983 (n : Nat) : run0 table (0*n+23) (z983.eval n) = some (z984.eval n) :=
  Packed.run_sound table [.steps 23] h983 n

theorem h984 : Packed.run table [.right 1 50] z984 = some ⟨z985,50,0⟩ := by decide +kernel
theorem r984 (n : Nat) : run0 table (50*n+0) (z984.eval n) = some (z985.eval n) :=
  Packed.run_sound table [.right 1 50] h984 n

theorem h985 : Packed.run table [.steps 64] z985 = some ⟨z986,0,64⟩ := by decide +kernel
theorem r985 (n : Nat) : run0 table (0*n+64) (z985.eval n) = some (z986.eval n) :=
  Packed.run_sound table [.steps 64] h985 n

theorem h986 : Packed.run table [.steps 64] z986 = some ⟨z987,0,64⟩ := by decide +kernel
theorem r986 (n : Nat) : run0 table (0*n+64) (z986.eval n) = some (z987.eval n) :=
  Packed.run_sound table [.steps 64] h986 n

theorem h987 : Packed.run table [.steps 64] z987 = some ⟨z988,0,64⟩ := by decide +kernel
theorem r987 (n : Nat) : run0 table (0*n+64) (z987.eval n) = some (z988.eval n) :=
  Packed.run_sound table [.steps 64] h987 n

theorem h988 : Packed.run table [.steps 12] z988 = some ⟨z989,0,12⟩ := by decide +kernel
theorem r988 (n : Nat) : run0 table (0*n+12) (z988.eval n) = some (z989.eval n) :=
  Packed.run_sound table [.steps 12] h988 n

theorem h989 : Packed.run table [.left 1 90] z989 = some ⟨z990,90,0⟩ := by decide +kernel
theorem r989 (n : Nat) : run0 table (90*n+0) (z989.eval n) = some (z990.eval n) :=
  Packed.run_sound table [.left 1 90] h989 n

theorem h990 : Packed.run table [.steps 33] z990 = some ⟨z991,0,33⟩ := by decide +kernel
theorem r990 (n : Nat) : run0 table (0*n+33) (z990.eval n) = some (z991.eval n) :=
  Packed.run_sound table [.steps 33] h990 n

theorem h991 : Packed.run table [.left 0 266] z991 = some ⟨z992,266,0⟩ := by decide +kernel
theorem r991 (n : Nat) : run0 table (266*n+0) (z991.eval n) = some (z992.eval n) :=
  Packed.run_sound table [.left 0 266] h991 n

theorem part976 (n : Nat) : run0 table (588*n+579) (z976.eval n) = some (z992.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r976 n) (r977 n)) (affineJoin (r978 n) (r979 n))) (affineJoin (affineJoin (r980 n) (r981 n)) (affineJoin (r982 n) (r983 n)))) (affineJoin (affineJoin (affineJoin (r984 n) (r985 n)) (affineJoin (r986 n) (r987 n))) (affineJoin (affineJoin (r988 n) (r989 n)) (affineJoin (r990 n) (r991 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

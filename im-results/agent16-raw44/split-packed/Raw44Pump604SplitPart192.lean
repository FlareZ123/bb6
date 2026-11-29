import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h192 : Packed.run table [.steps 64] z192 = some ⟨z193,0,64⟩ := by decide +kernel
theorem r192 (n : Nat) : run0 table (0*n+64) (z192.eval n) = some (z193.eval n) :=
  Packed.run_sound table [.steps 64] h192 n

theorem h193 : Packed.run table [.steps 64] z193 = some ⟨z194,0,64⟩ := by decide +kernel
theorem r193 (n : Nat) : run0 table (0*n+64) (z193.eval n) = some (z194.eval n) :=
  Packed.run_sound table [.steps 64] h193 n

theorem h194 : Packed.run table [.steps 64] z194 = some ⟨z195,0,64⟩ := by decide +kernel
theorem r194 (n : Nat) : run0 table (0*n+64) (z194.eval n) = some (z195.eval n) :=
  Packed.run_sound table [.steps 64] h194 n

theorem h195 : Packed.run table [.steps 31] z195 = some ⟨z196,0,31⟩ := by decide +kernel
theorem r195 (n : Nat) : run0 table (0*n+31) (z195.eval n) = some (z196.eval n) :=
  Packed.run_sound table [.steps 31] h195 n

theorem h196 : Packed.run table [.right 1 182] z196 = some ⟨z197,182,0⟩ := by decide +kernel
theorem r196 (n : Nat) : run0 table (182*n+0) (z196.eval n) = some (z197.eval n) :=
  Packed.run_sound table [.right 1 182] h196 n

theorem h197 : Packed.run table [.steps 23] z197 = some ⟨z198,0,23⟩ := by decide +kernel
theorem r197 (n : Nat) : run0 table (0*n+23) (z197.eval n) = some (z198.eval n) :=
  Packed.run_sound table [.steps 23] h197 n

theorem h198 : Packed.run table [.right 1 50] z198 = some ⟨z199,50,0⟩ := by decide +kernel
theorem r198 (n : Nat) : run0 table (50*n+0) (z198.eval n) = some (z199.eval n) :=
  Packed.run_sound table [.right 1 50] h198 n

theorem h199 : Packed.run table [.steps 60] z199 = some ⟨z200,0,60⟩ := by decide +kernel
theorem r199 (n : Nat) : run0 table (0*n+60) (z199.eval n) = some (z200.eval n) :=
  Packed.run_sound table [.steps 60] h199 n

theorem h200 : Packed.run table [.left 1 90] z200 = some ⟨z201,90,0⟩ := by decide +kernel
theorem r200 (n : Nat) : run0 table (90*n+0) (z200.eval n) = some (z201.eval n) :=
  Packed.run_sound table [.left 1 90] h200 n

theorem h201 : Packed.run table [.steps 33] z201 = some ⟨z202,0,33⟩ := by decide +kernel
theorem r201 (n : Nat) : run0 table (0*n+33) (z201.eval n) = some (z202.eval n) :=
  Packed.run_sound table [.steps 33] h201 n

theorem h202 : Packed.run table [.left 0 266] z202 = some ⟨z203,266,0⟩ := by decide +kernel
theorem r202 (n : Nat) : run0 table (266*n+0) (z202.eval n) = some (z203.eval n) :=
  Packed.run_sound table [.left 0 266] h202 n

theorem h203 : Packed.run table [.steps 64] z203 = some ⟨z204,0,64⟩ := by decide +kernel
theorem r203 (n : Nat) : run0 table (0*n+64) (z203.eval n) = some (z204.eval n) :=
  Packed.run_sound table [.steps 64] h203 n

theorem h204 : Packed.run table [.steps 64] z204 = some ⟨z205,0,64⟩ := by decide +kernel
theorem r204 (n : Nat) : run0 table (0*n+64) (z204.eval n) = some (z205.eval n) :=
  Packed.run_sound table [.steps 64] h204 n

theorem h205 : Packed.run table [.steps 64] z205 = some ⟨z206,0,64⟩ := by decide +kernel
theorem r205 (n : Nat) : run0 table (0*n+64) (z205.eval n) = some (z206.eval n) :=
  Packed.run_sound table [.steps 64] h205 n

theorem h206 : Packed.run table [.steps 49] z206 = some ⟨z207,0,49⟩ := by decide +kernel
theorem r206 (n : Nat) : run0 table (0*n+49) (z206.eval n) = some (z207.eval n) :=
  Packed.run_sound table [.steps 49] h206 n

theorem h207 : Packed.run table [.right 1 182] z207 = some ⟨z208,182,0⟩ := by decide +kernel
theorem r207 (n : Nat) : run0 table (182*n+0) (z207.eval n) = some (z208.eval n) :=
  Packed.run_sound table [.right 1 182] h207 n

theorem part192 (n : Nat) : run0 table (770*n+580) (z192.eval n) = some (z208.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r192 n) (r193 n)) (affineJoin (r194 n) (r195 n))) (affineJoin (affineJoin (r196 n) (r197 n)) (affineJoin (r198 n) (r199 n)))) (affineJoin (affineJoin (affineJoin (r200 n) (r201 n)) (affineJoin (r202 n) (r203 n))) (affineJoin (affineJoin (r204 n) (r205 n)) (affineJoin (r206 n) (r207 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem h736 : Packed.run table [.steps 64] z736 = some ⟨z737,0,64⟩ := by decide +kernel
theorem r736 (n : Nat) : run0 table (0*n+64) (z736.eval n) = some (z737.eval n) :=
  Packed.run_sound table [.steps 64] h736 n

theorem h737 : Packed.run table [.steps 37] z737 = some ⟨z738,0,37⟩ := by decide +kernel
theorem r737 (n : Nat) : run0 table (0*n+37) (z737.eval n) = some (z738.eval n) :=
  Packed.run_sound table [.steps 37] h737 n

theorem h738 : Packed.run table [.right 1 182] z738 = some ⟨z739,182,0⟩ := by decide +kernel
theorem r738 (n : Nat) : run0 table (182*n+0) (z738.eval n) = some (z739.eval n) :=
  Packed.run_sound table [.right 1 182] h738 n

theorem h739 : Packed.run table [.steps 23] z739 = some ⟨z740,0,23⟩ := by decide +kernel
theorem r739 (n : Nat) : run0 table (0*n+23) (z739.eval n) = some (z740.eval n) :=
  Packed.run_sound table [.steps 23] h739 n

theorem h740 : Packed.run table [.right 1 50] z740 = some ⟨z741,50,0⟩ := by decide +kernel
theorem r740 (n : Nat) : run0 table (50*n+0) (z740.eval n) = some (z741.eval n) :=
  Packed.run_sound table [.right 1 50] h740 n

theorem h741 : Packed.run table [.steps 64] z741 = some ⟨z742,0,64⟩ := by decide +kernel
theorem r741 (n : Nat) : run0 table (0*n+64) (z741.eval n) = some (z742.eval n) :=
  Packed.run_sound table [.steps 64] h741 n

theorem h742 : Packed.run table [.steps 64] z742 = some ⟨z743,0,64⟩ := by decide +kernel
theorem r742 (n : Nat) : run0 table (0*n+64) (z742.eval n) = some (z743.eval n) :=
  Packed.run_sound table [.steps 64] h742 n

theorem h743 : Packed.run table [.steps 2] z743 = some ⟨z744,0,2⟩ := by decide +kernel
theorem r743 (n : Nat) : run0 table (0*n+2) (z743.eval n) = some (z744.eval n) :=
  Packed.run_sound table [.steps 2] h743 n

theorem h744 : Packed.run table [.left 1 90] z744 = some ⟨z745,90,0⟩ := by decide +kernel
theorem r744 (n : Nat) : run0 table (90*n+0) (z744.eval n) = some (z745.eval n) :=
  Packed.run_sound table [.left 1 90] h744 n

theorem h745 : Packed.run table [.steps 33] z745 = some ⟨z746,0,33⟩ := by decide +kernel
theorem r745 (n : Nat) : run0 table (0*n+33) (z745.eval n) = some (z746.eval n) :=
  Packed.run_sound table [.steps 33] h745 n

theorem h746 : Packed.run table [.left 0 266] z746 = some ⟨z747,266,0⟩ := by decide +kernel
theorem r746 (n : Nat) : run0 table (266*n+0) (z746.eval n) = some (z747.eval n) :=
  Packed.run_sound table [.left 0 266] h746 n

theorem h747 : Packed.run table [.steps 64] z747 = some ⟨z748,0,64⟩ := by decide +kernel
theorem r747 (n : Nat) : run0 table (0*n+64) (z747.eval n) = some (z748.eval n) :=
  Packed.run_sound table [.steps 64] h747 n

theorem h748 : Packed.run table [.steps 64] z748 = some ⟨z749,0,64⟩ := by decide +kernel
theorem r748 (n : Nat) : run0 table (0*n+64) (z748.eval n) = some (z749.eval n) :=
  Packed.run_sound table [.steps 64] h748 n

theorem h749 : Packed.run table [.steps 64] z749 = some ⟨z750,0,64⟩ := by decide +kernel
theorem r749 (n : Nat) : run0 table (0*n+64) (z749.eval n) = some (z750.eval n) :=
  Packed.run_sound table [.steps 64] h749 n

theorem h750 : Packed.run table [.steps 58] z750 = some ⟨z751,0,58⟩ := by decide +kernel
theorem r750 (n : Nat) : run0 table (0*n+58) (z750.eval n) = some (z751.eval n) :=
  Packed.run_sound table [.steps 58] h750 n

theorem h751 : Packed.run table [.steps 64] z751 = some ⟨z752,0,64⟩ := by decide +kernel
theorem r751 (n : Nat) : run0 table (0*n+64) (z751.eval n) = some (z752.eval n) :=
  Packed.run_sound table [.steps 64] h751 n

theorem part736 (n : Nat) : run0 table (588*n+601) (z736.eval n) = some (z752.eval n) :=
  (affineJoin (affineJoin (affineJoin (affineJoin (r736 n) (r737 n)) (affineJoin (r738 n) (r739 n))) (affineJoin (affineJoin (r740 n) (r741 n)) (affineJoin (r742 n) (r743 n)))) (affineJoin (affineJoin (affineJoin (r744 n) (r745 n)) (affineJoin (r746 n) (r747 n))) (affineJoin (affineJoin (r748 n) (r749 n)) (affineJoin (r750 n) (r751 n)))))

end BB6Coverage.Agent16.Raw44Pump604Split

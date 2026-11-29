import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh48 : run0 table 100 e48 = some e49 := by decide +kernel

theorem eh49 : run0 table 100 e49 = some e50 := by decide +kernel

theorem eh50 : run0 table 100 e50 = some e51 := by decide +kernel

theorem eh51 : run0 table 100 e51 = some e52 := by decide +kernel

theorem eh52 : run0 table 100 e52 = some e53 := by decide +kernel

theorem eh53 : run0 table 100 e53 = some e54 := by decide +kernel

theorem eh54 : run0 table 100 e54 = some e55 := by decide +kernel

theorem eh55 : run0 table 100 e55 = some e56 := by decide +kernel

theorem eh56 : run0 table 100 e56 = some e57 := by decide +kernel

theorem eh57 : run0 table 100 e57 = some e58 := by decide +kernel

theorem eh58 : run0 table 100 e58 = some e59 := by decide +kernel

theorem eh59 : run0 table 100 e59 = some e60 := by decide +kernel

theorem ep48 : run0 table 1200 e48 = some e60 :=
  (join0 (join0 (join0 eh48 (join0 eh49 eh50)) (join0 eh51 (join0 eh52 eh53))) (join0 (join0 eh54 (join0 eh55 eh56)) (join0 eh57 (join0 eh58 eh59))))

end BB6Coverage.Agent16.Raw44Pump604Split

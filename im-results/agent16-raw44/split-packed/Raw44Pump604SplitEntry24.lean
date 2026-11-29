import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh24 : run0 table 100 e24 = some e25 := by decide +kernel

theorem eh25 : run0 table 100 e25 = some e26 := by decide +kernel

theorem eh26 : run0 table 100 e26 = some e27 := by decide +kernel

theorem eh27 : run0 table 100 e27 = some e28 := by decide +kernel

theorem eh28 : run0 table 100 e28 = some e29 := by decide +kernel

theorem eh29 : run0 table 100 e29 = some e30 := by decide +kernel

theorem eh30 : run0 table 100 e30 = some e31 := by decide +kernel

theorem eh31 : run0 table 100 e31 = some e32 := by decide +kernel

theorem eh32 : run0 table 100 e32 = some e33 := by decide +kernel

theorem eh33 : run0 table 100 e33 = some e34 := by decide +kernel

theorem eh34 : run0 table 100 e34 = some e35 := by decide +kernel

theorem eh35 : run0 table 100 e35 = some e36 := by decide +kernel

theorem ep24 : run0 table 1200 e24 = some e36 :=
  (join0 (join0 (join0 eh24 (join0 eh25 eh26)) (join0 eh27 (join0 eh28 eh29))) (join0 (join0 eh30 (join0 eh31 eh32)) (join0 eh33 (join0 eh34 eh35))))

end BB6Coverage.Agent16.Raw44Pump604Split

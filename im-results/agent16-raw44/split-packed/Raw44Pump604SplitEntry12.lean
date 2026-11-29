import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh12 : run0 table 100 e12 = some e13 := by decide +kernel

theorem eh13 : run0 table 100 e13 = some e14 := by decide +kernel

theorem eh14 : run0 table 100 e14 = some e15 := by decide +kernel

theorem eh15 : run0 table 100 e15 = some e16 := by decide +kernel

theorem eh16 : run0 table 100 e16 = some e17 := by decide +kernel

theorem eh17 : run0 table 100 e17 = some e18 := by decide +kernel

theorem eh18 : run0 table 100 e18 = some e19 := by decide +kernel

theorem eh19 : run0 table 100 e19 = some e20 := by decide +kernel

theorem eh20 : run0 table 100 e20 = some e21 := by decide +kernel

theorem eh21 : run0 table 100 e21 = some e22 := by decide +kernel

theorem eh22 : run0 table 100 e22 = some e23 := by decide +kernel

theorem eh23 : run0 table 100 e23 = some e24 := by decide +kernel

theorem ep12 : run0 table 1200 e12 = some e24 :=
  (join0 (join0 (join0 eh12 (join0 eh13 eh14)) (join0 eh15 (join0 eh16 eh17))) (join0 (join0 eh18 (join0 eh19 eh20)) (join0 eh21 (join0 eh22 eh23))))

end BB6Coverage.Agent16.Raw44Pump604Split

import Raw44Pump302SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump302Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh0 : run0 table 100 e0 = some e1 := by decide +kernel

theorem eh1 : run0 table 100 e1 = some e2 := by decide +kernel

theorem eh2 : run0 table 100 e2 = some e3 := by decide +kernel

theorem eh3 : run0 table 100 e3 = some e4 := by decide +kernel

theorem eh4 : run0 table 100 e4 = some e5 := by decide +kernel

theorem eh5 : run0 table 100 e5 = some e6 := by decide +kernel

theorem eh6 : run0 table 100 e6 = some e7 := by decide +kernel

theorem eh7 : run0 table 100 e7 = some e8 := by decide +kernel

theorem eh8 : run0 table 100 e8 = some e9 := by decide +kernel

theorem eh9 : run0 table 100 e9 = some e10 := by decide +kernel

theorem eh10 : run0 table 100 e10 = some e11 := by decide +kernel

theorem eh11 : run0 table 100 e11 = some e12 := by decide +kernel

theorem ep0 : run0 table 1200 e0 = some e12 :=
  (join0 (join0 (join0 eh0 (join0 eh1 eh2)) (join0 eh3 (join0 eh4 eh5))) (join0 (join0 eh6 (join0 eh7 eh8)) (join0 eh9 (join0 eh10 eh11))))

end BB6Coverage.Agent16.Raw44Pump302Split

import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh60 : run0 table 100 e60 = some e61 := by decide +kernel

theorem eh61 : run0 table 100 e61 = some e62 := by decide +kernel

theorem eh62 : run0 table 100 e62 = some e63 := by decide +kernel

theorem eh63 : run0 table 100 e63 = some e64 := by decide +kernel

theorem eh64 : run0 table 100 e64 = some e65 := by decide +kernel

theorem eh65 : run0 table 100 e65 = some e66 := by decide +kernel

theorem eh66 : run0 table 100 e66 = some e67 := by decide +kernel

theorem eh67 : run0 table 100 e67 = some e68 := by decide +kernel

theorem eh68 : run0 table 100 e68 = some e69 := by decide +kernel

theorem eh69 : run0 table 100 e69 = some e70 := by decide +kernel

theorem eh70 : run0 table 100 e70 = some e71 := by decide +kernel

theorem eh71 : run0 table 100 e71 = some e72 := by decide +kernel

theorem ep60 : run0 table 1200 e60 = some e72 :=
  (join0 (join0 (join0 eh60 (join0 eh61 eh62)) (join0 eh63 (join0 eh64 eh65))) (join0 (join0 eh66 (join0 eh67 eh68)) (join0 eh69 (join0 eh70 eh71))))

end BB6Coverage.Agent16.Raw44Pump604Split

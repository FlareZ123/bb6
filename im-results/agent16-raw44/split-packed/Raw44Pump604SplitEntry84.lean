import Raw44Pump604SplitBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Pump604Split
open BB6Coverage Agent31Pump Auto Packed Chunked

theorem eh84 : run0 table 100 e84 = some e85 := by decide +kernel

theorem eh85 : run0 table 100 e85 = some e86 := by decide +kernel

theorem eh86 : run0 table 100 e86 = some e87 := by decide +kernel

theorem eh87 : run0 table 100 e87 = some e88 := by decide +kernel

theorem eh88 : run0 table 100 e88 = some e89 := by decide +kernel

theorem eh89 : run0 table 100 e89 = some e90 := by decide +kernel

theorem eh90 : run0 table 63 e90 = some e91 := by decide +kernel

theorem ep84 : run0 table 663 e84 = some e91 :=
  (join0 (join0 eh84 (join0 eh85 eh86)) (join0 (join0 eh87 eh88) (join0 eh89 eh90)))

end BB6Coverage.Agent16.Raw44Pump604Split

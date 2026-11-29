import F368ExcursionData
namespace F368.Excursion302
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem group13_checked : group13.all (fun b => b.all rowCheck) = true := by
  decide +kernel

#print axioms group13_checked
end F368.Excursion302

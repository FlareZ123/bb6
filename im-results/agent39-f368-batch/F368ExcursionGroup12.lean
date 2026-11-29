import F368ExcursionData
namespace F368.Excursion302
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem group12_checked : group12.all (fun b => b.all rowCheck) = true := by
  decide +kernel

#print axioms group12_checked
end F368.Excursion302

import Raw36D104Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent18D104Late
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent19CanonicalPartial BB6.Agent18CanonicalJoin
def table0 : PartialMachine := FAR.fromCodes [7, 21, 11, 24, 13, 3, 12, 16, 3, 18, 14, 1]
theorem covered0 : Cover (WeightedBound 2100) table0 := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 6 (.cycle 0 265 true (-9)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
#print axioms covered0
def table1 : PartialMachine := FAR.fromCodes [7, 14, 11, 5, 13, 21, 12, 16, 3, 18, 24, 4]
theorem covered1 : Cover (WeightedBound 2100) table1 := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 6 (.cycle 146 416 true (-6)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
#print axioms covered1
def table2 : PartialMachine := FAR.fromCodes [7, 14, 11, 5, 13, 23, 12, 16, 3, 18, 24, 13]
theorem covered2 : Cover (WeightedBound 2100) table2 := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 6 (.cycle 144 406 true (-6)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
#print axioms covered2
end BB6.Agent18D104Late

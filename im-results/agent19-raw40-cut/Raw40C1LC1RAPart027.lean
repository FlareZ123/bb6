import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p23 := refine p (2,true) (some ⟨true,true,5⟩)
def t23 : PartialAudit := .unresolved
theorem c23 : canonicalCheck 89 p23 6 t23 = true := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA

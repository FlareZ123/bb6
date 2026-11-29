import Raw112Canonical38AfterRaw39
import Raw44Top

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44Canonical38MembershipProbe

/-- Exact literal-table matches for the Raw44 seven-hole parent in the
    accepted Canonical38 roster. The CI log reports this count; the probe
    intentionally makes no membership claim until that value is inspected. -/
def matches :=
  BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
    (fun e => BB6.Agent31FourHoleRoster.sameTable e.2 BB6.Agent16Raw44Top.parent)

#eval matches.length

theorem probe : True := by
  trivial

#print axioms probe
end BB6.Agent16Raw44Canonical38MembershipProbe

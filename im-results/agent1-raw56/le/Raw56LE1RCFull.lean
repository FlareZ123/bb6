import Raw56LE1RCBank
import Raw56LEMotif22621
import Raw56LE22924
import Raw56LE22925
import Raw56LE22928
import Raw56LE22934
import Raw56LE22923
import Raw56LE22935
import Raw56LE23040
import Raw56LE24607
import Raw56LE23011Cover
import Raw56LE23125Bound

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RCFull
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent11Raw56.LE1RCBank

abbrev p := BB6.Agent11Raw56.LE1RCPartial.p

/-- Proof-carrying bank for the exact eleven residuals of the accepted
    46243053290 frontier; nine nonhalting cylinders and two bounded cylinders. -/
def bank : List (Entry 1000000) := [
  nonhalt 1000000 BB6.Agent1Raw56.LEMotif.M22621.table (by decide) BB6.Agent1Raw56.LEMotif.M22621.never,
  nonhalt 1000000 BB6.Agent11Raw56.LE22924.table (by decide) BB6.Agent11Raw56.LE22924.never,
  nonhalt 1000000 BB6.Agent4Raw56.LE22925.table (by decide) BB6.Agent4Raw56.LE22925.never,
  nonhalt 1000000 BB6.Agent11Raw56.LE22928.table (by decide) BB6.Agent11Raw56.LE22928.never,
  nonhalt 1000000 BB6.Agent11Raw56.LE22934.table (by decide) BB6.Agent11Raw56.LE22934.never,
  nonhalt 1000000 BB6.Agent11Raw56.LE22923.table (by decide) BB6.Agent11Raw56.LE22923.never,
  nonhalt 1000000 BB6.Agent11Raw56.LE22935.table (by decide) BB6.Agent11Raw56.LE22935.never,
  nonhalt 1000000 BB6.Agent4Raw56.LE23040.table (by decide) BB6.Agent4Raw56.LE23040.never,
  nonhalt 1000000 BB6.Agent4Raw56.LE24607.table23042 (by decide) BB6.Agent4Raw56.LE24607.never23042,
  widen (by decide : 7014 ≤ 1000000)
    ⟨BB6.Agent1Raw56.LE23011Cover.p, BB6.Agent1Raw56.LE23011Cover.all_quotient⟩,
  ⟨BB6.Agent11Raw56.LE1RC23125.p, BB6.Agent11Raw56.LE1RC23125.all_quotient⟩]

theorem exact_residual_count : BB6.Agent11Raw56.LE1RCPartial.remaining.length = 11 :=
  BB6.Agent11Raw56.LE1RCPartial.residual_count

theorem checked : covered 1000000 bank = true := by decide +kernel

theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 1000000 m :=
  LE1RCBank.all_quotient (by decide) bank checked m hm

theorem cover : Cover (WeightedBound 1000000) p :=
  LE1RCBank.cover (by decide) bank checked

#print axioms exact_residual_count
#print axioms checked
#print axioms all_quotient
#print axioms cover
end BB6.Agent11Raw56.LE1RCFull

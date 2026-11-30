import D0CertifiedReplay
namespace BB6.Agent14Holdout11
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- This artificial empty-left tape has exclusively positive even runs
    and two-zero gaps. It is not claimed reachable from the blank tape.
    Any proposed invariant accepting every such tape is too weak. -/
def evenObstruction : Nat := pre 2 (4*pre 6 (4*pre 4 0))

theorem evenObstruction_data : evenObstruction=62451 := by decide

theorem evenObstruction_halts :
    nrun 5663 (d0 0 (pre 5 (4*evenObstruction))) = none := by decide

theorem evenObstruction_live_before :
    nrun 5662 (d0 0 (pre 5 (4*evenObstruction))) ≠ none := by decide

#print axioms evenObstruction_halts
#print axioms evenObstruction_live_before
end BB6.Agent14Holdout11

import Box27ProofBank
import Box27Counter0011
import Box27Counter0178
import Box27Counter0383
import Box27D14V18Alternating

namespace BB6.Agent49.Box27ReturnBank
open BB6Coverage
open BB6.Agent49.Box27ProofBank

/-- Eight independently proved all-time nonhalting cylinders: three new
recursive-return witnesses and their E/F conjugates, plus the existing
D14/V18 alternating-growth witness and its conjugate. -/
def bank (B : Nat) : Array (Certified B) := #[
  fromNever B BB6Coverage.Agent31Pump.Counter0011.table
    BB6Coverage.Agent31Pump.Counter0011.never,
  conjugate B (fromNever B BB6Coverage.Agent31Pump.Counter0011.table
    BB6Coverage.Agent31Pump.Counter0011.never),
  fromNever B BB6Coverage.Agent31Pump.Counter0178.table
    BB6Coverage.Agent31Pump.Counter0178.never,
  conjugate B (fromNever B BB6Coverage.Agent31Pump.Counter0178.table
    BB6Coverage.Agent31Pump.Counter0178.never),
  fromNever B BB6Coverage.Agent31Pump.Counter0383.table
    BB6Coverage.Agent31Pump.Counter0383.never,
  conjugate B (fromNever B BB6Coverage.Agent31Pump.Counter0383.table
    BB6Coverage.Agent31Pump.Counter0383.never),
  fromNever B BB6.Agent49.Box27D14V18Alternating.p
    BB6.Agent49.Box27D14V18Alternating.never,
  conjugate B (fromNever B BB6.Agent49.Box27D14V18Alternating.p
    BB6.Agent49.Box27D14V18Alternating.never)
]

/-- The exact partial tables consumed by Box27OrbitTree's certified leaves. -/
def known (B : Nat) : Array PartialMachine := tables B (bank B)

theorem knownCount (B : Nat) : (known B).size = 8 := by rfl

theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h

#print axioms knownCount
#print axioms knownGood
end BB6.Agent49.Box27ReturnBank

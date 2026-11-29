import Box27ProofBank
import Box27Counter0011
import Box27Counter0178
import Box27Counter0383
import Box27D14V18Alternating
import Box27D12V20Alternating
import Box27D12V20Sweeps

namespace BB6.Agent49.Box27ReturnBank
open BB6Coverage
open BB6.Agent49.Box27ProofBank

/-- Eight nonhalting cylinders and their E/F conjugates. -/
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
    BB6.Agent49.Box27D14V18Alternating.never),
  fromNever B BB6.Agent49.Box27D12V20Alternating.p BB6.Agent49.Box27D12V20Alternating.never,
  conjugate B (fromNever B BB6.Agent49.Box27D12V20Alternating.p BB6.Agent49.Box27D12V20Alternating.never),
  fromNever B (BB6.Agent49.Box27D12V20Sweeps.p false) (BB6.Agent49.Box27D12V20Sweeps.never false),
  conjugate B (fromNever B (BB6.Agent49.Box27D12V20Sweeps.p false) (BB6.Agent49.Box27D12V20Sweeps.never false)),
  fromNever B (BB6.Agent49.Box27D12V20Sweeps.p true) (BB6.Agent49.Box27D12V20Sweeps.never true),
  conjugate B (fromNever B (BB6.Agent49.Box27D12V20Sweeps.p true) (BB6.Agent49.Box27D12V20Sweeps.never true)),
  fromNever B BB6.Agent49.Box27D12V20Sweeps.pThird BB6.Agent49.Box27D12V20Sweeps.neverThird,
  conjugate B (fromNever B BB6.Agent49.Box27D12V20Sweeps.pThird BB6.Agent49.Box27D12V20Sweeps.neverThird)
]

/-- The exact partial tables consumed by Box27OrbitTree's certified leaves. -/
def known (B : Nat) : Array PartialMachine := tables B (bank B)

theorem knownCount (B : Nat) : (known B).size = 16 := by simp [known,tables,bank]

theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h

#print axioms knownCount
#print axioms knownGood
end BB6.Agent49.Box27ReturnBank

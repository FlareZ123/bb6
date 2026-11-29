import F412F1AllKnownAudit
import F412F1TwinSweep

namespace BB6.Agent26F412F1Registry
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft

structure GrowthLeaf where
  table : PartialMachine
  sound : ∀ m, compatible table m → NeverHalts m

/-- The 46 newly formalized F1-side cylinders, with their kernel proofs. -/
def growthLeaves : List GrowthLeaf := [
  { table := BB6.Agent26F412F1FiveUnary.p .a,
    sound := BB6.Agent26F412F1FiveUnary.never .a },
  { table := BB6.Agent26F412F1FiveUnary.p .b,
    sound := BB6.Agent26F412F1FiveUnary.never .b },
  { table := BB6.Agent26F412F1FiveUnary.p .c,
    sound := BB6.Agent26F412F1FiveUnary.never .c },
  { table := BB6.Agent26F412F1FiveUnary.p .d,
    sound := BB6.Agent26F412F1FiveUnary.never .d },
  { table := BB6.Agent26F412F1FiveUnary.p .e,
    sound := BB6.Agent26F412F1FiveUnary.never .e },

  { table := BB6.Agent26F412F1Alternating.p .a,
    sound := BB6.Agent26F412F1Alternating.never .a },
  { table := BB6.Agent26F412F1Alternating.p .b,
    sound := BB6.Agent26F412F1Alternating.never .b },
  { table := BB6.Agent26F412F1Alternating.p .c,
    sound := BB6.Agent26F412F1Alternating.never .c },
  { table := BB6.Agent26F412F1Alternating.p .d,
    sound := BB6.Agent26F412F1Alternating.never .d },

  { table := BB6.Agent26F412F1Auto.Case2.p,
    sound := BB6.Agent26F412F1Auto.Case2.never },
  { table := BB6.Agent26F412F1Auto.Case3.p,
    sound := BB6.Agent26F412F1Auto.Case3.never },
  { table := BB6.Agent26F412F1Auto.Case4.p,
    sound := BB6.Agent26F412F1Auto.Case4.never },
  { table := BB6.Agent26F412F1Auto.Case7.p,
    sound := BB6.Agent26F412F1Auto.Case7.never },
  { table := BB6.Agent26F412F1Auto.Case8.p,
    sound := BB6.Agent26F412F1Auto.Case8.never },
  { table := BB6.Agent26F412F1Auto.Case16.p,
    sound := BB6.Agent26F412F1Auto.Case16.never },
  { table := BB6.Agent26F412F1Auto.Case17.p,
    sound := BB6.Agent26F412F1Auto.Case17.never },
  { table := BB6.Agent26F412F1Auto.Case19.p,
    sound := BB6.Agent26F412F1Auto.Case19.never },
  { table := BB6.Agent26F412F1Auto.Case20.p,
    sound := BB6.Agent26F412F1Auto.Case20.never },
  { table := BB6.Agent26F412F1Auto.Case21.p,
    sound := BB6.Agent26F412F1Auto.Case21.never },
  { table := BB6.Agent26F412F1Auto.Case22.p,
    sound := BB6.Agent26F412F1Auto.Case22.never },
  { table := BB6.Agent26F412F1Auto.Case27.p,
    sound := BB6.Agent26F412F1Auto.Case27.never },
  { table := BB6.Agent26F412F1Auto.Case28.p,
    sound := BB6.Agent26F412F1Auto.Case28.never },
  { table := BB6.Agent26F412F1Auto.Case29.p,
    sound := BB6.Agent26F412F1Auto.Case29.never },
  { table := BB6.Agent26F412F1Auto.Case30.p,
    sound := BB6.Agent26F412F1Auto.Case30.never },
  { table := BB6.Agent26F412F1Auto.Case36.p,
    sound := BB6.Agent26F412F1Auto.Case36.never },
  { table := BB6.Agent26F412F1Auto.Case37.p,
    sound := BB6.Agent26F412F1Auto.Case37.never },
  { table := BB6.Agent26F412F1Auto.Case38.p,
    sound := BB6.Agent26F412F1Auto.Case38.never },
  { table := BB6.Agent26F412F1Auto.Case39.p,
    sound := BB6.Agent26F412F1Auto.Case39.never },
  { table := BB6.Agent26F412F1Auto.Case40.p,
    sound := BB6.Agent26F412F1Auto.Case40.never },
  { table := BB6.Agent26F412F1Auto.Case41.p,
    sound := BB6.Agent26F412F1Auto.Case41.never },

  { table := BB6.Agent26F412F1Auto.Case0.p,
    sound := BB6.Agent26F412F1Auto.Case0.never },
  { table := BB6.Agent26F412F1Auto.Case6.p,
    sound := BB6.Agent26F412F1Auto.Case6.never },
  { table := BB6.Agent26F412F1Auto.Case5.p,
    sound := BB6.Agent26F412F1Auto.Case5.never },
  { table := BB6.Agent26F412F1Auto.Case12.p,
    sound := BB6.Agent26F412F1Auto.Case12.never },
  { table := BB6.Agent26F412F1Auto.Case18.p,
    sound := BB6.Agent26F412F1Auto.Case18.never },

  { table := BB6.Agent26F412F1Side.Case0.p,
    sound := BB6.Agent26F412F1Side.Case0.never },
  { table := BB6.Agent26F412F1Side.Case1.p,
    sound := BB6.Agent26F412F1Side.Case1.never },
  { table := BB6.Agent26F412F1Side.Case2.p,
    sound := BB6.Agent26F412F1Side.Case2.never },
  { table := BB6.Agent26F412F1Side.Case3.p,
    sound := BB6.Agent26F412F1Side.Case3.never },
  { table := BB6.Agent26F412F1Side.Case4.p,
    sound := BB6.Agent26F412F1Side.Case4.never },

  { table := BB6.Agent26F412F1Binary.p,
    sound := BB6.Agent26F412F1Binary.never },

  { table := BB6.Agent26F412F1BinaryPair.p false false,
    sound := BB6.Agent26F412F1BinaryPair.never false false },
  { table := BB6.Agent26F412F1BinaryPair.p false true,
    sound := BB6.Agent26F412F1BinaryPair.never false true },
  { table := BB6.Agent26F412F1BinaryPair.p true false,
    sound := BB6.Agent26F412F1BinaryPair.never true false },
  { table := BB6.Agent26F412F1BinaryPair.p true true,
    sound := BB6.Agent26F412F1BinaryPair.never true true },

  { table := BB6.Agent26F412F1Counter9.p,
    sound := BB6.Agent26F412F1Counter9.never },

  { table := BB6.Agent26F412F1Unary.p .zeroLB,
    sound := BB6.Agent26F412F1Unary.never .zeroLB },
  { table := BB6.Agent26F412F1Unary.p .zeroLE,
    sound := BB6.Agent26F412F1Unary.never .zeroLE },
  { table := BB6.Agent26F412F1Unary.p .oneLB,
    sound := BB6.Agent26F412F1Unary.never .oneLB },
  { table := BB6.Agent26F412F1Unary.p .oneLE,
    sound := BB6.Agent26F412F1Unary.never .oneLE },
  { table := BB6.Agent26F412F1Unary.p .oneRB,
    sound := BB6.Agent26F412F1Unary.never .oneRB },

  { table := BB6.Agent26F412F1Auto.Case101.p,
    sound := BB6.Agent26F412F1Auto.Case101.never },
  { table := BB6.Agent26F412F1Auto.Case103.p,
    sound := BB6.Agent26F412F1Auto.Case103.never },
  { table := BB6.Agent26F412F1Auto.Case104.p,
    sound := BB6.Agent26F412F1Auto.Case104.never },
  { table := BB6.Agent26F412F1Auto.Case105.p,
    sound := BB6.Agent26F412F1Auto.Case105.never },
  { table := BB6.Agent26F412F1Auto.Case102.p,
    sound := BB6.Agent26F412F1Auto.Case102.never },
  { table := BB6.Agent26F412F1Auto.Case106.p,
    sound := BB6.Agent26F412F1Auto.Case106.never },

  { table := BB6.Agent26F412F1Auto.Case201.p,
    sound := BB6.Agent26F412F1Auto.Case201.never },
  { table := BB6.Agent26F412F1Auto.Case202.p,
    sound := BB6.Agent26F412F1Auto.Case202.never },
  { table := BB6.Agent26F412F1Auto.Case203.p,
    sound := BB6.Agent26F412F1Auto.Case203.never },
  { table := BB6.Agent26F412F1Auto.Case204.p,
    sound := BB6.Agent26F412F1Auto.Case204.never },
  { table := BB6.Agent26F412F1Auto.Case205.p,
    sound := BB6.Agent26F412F1Auto.Case205.never },
  { table := BB6.Agent26F412F1Auto.Case206.p,
    sound := BB6.Agent26F412F1Auto.Case206.never },
  { table := BB6.Agent26F412F1Auto.Case207.p,
    sound := BB6.Agent26F412F1Auto.Case207.never },

  { table := BB6.Agent26F412F1Auto.Case208.p,
    sound := BB6.Agent26F412F1Auto.Case208.never },
  { table := BB6.Agent26F412F1Auto.Case209.p,
    sound := BB6.Agent26F412F1Auto.Case209.never },
  { table := BB6.Agent26F412F1Auto.Case210.p,
    sound := BB6.Agent26F412F1Auto.Case210.never },
  { table := BB6.Agent26F412F1Auto.Case211.p,
    sound := BB6.Agent26F412F1Auto.Case211.never },
  { table := BB6.Agent26F412F1Auto.Case212.p,
    sound := BB6.Agent26F412F1Auto.Case212.never },
  { table := BB6.Agent26F412F1Auto.Case213.p,
    sound := BB6.Agent26F412F1Auto.Case213.never },
  { table := BB6.Agent26F412F1Auto.Case214.p,
    sound := BB6.Agent26F412F1Auto.Case214.never },
  { table := BB6.Agent26F412F1Auto.Case215.p,
    sound := BB6.Agent26F412F1Auto.Case215.never },
  { table := BB6.Agent26F412F1Auto.Case216.p,
    sound := BB6.Agent26F412F1Auto.Case216.never },
  { table := BB6.Agent26F412F1Auto.Case217.p,
    sound := BB6.Agent26F412F1Auto.Case217.never },

  { table := BB6.Agent26F412F1Auto.Case218.p,
    sound := BB6.Agent26F412F1Auto.Case218.never },
  { table := BB6.Agent26F412F1Auto.Case219.p,
    sound := BB6.Agent26F412F1Auto.Case219.never },
  { table := BB6.Agent26F412F1Auto.Case220.p,
    sound := BB6.Agent26F412F1Auto.Case220.never },
  { table := BB6.Agent26F412F1Auto.Case221.p,
    sound := BB6.Agent26F412F1Auto.Case221.never },
  { table := BB6.Agent26F412F1Auto.Case222.p,
    sound := BB6.Agent26F412F1Auto.Case222.never },
  { table := BB6.Agent26F412F1Auto.Case224.p,
    sound := BB6.Agent26F412F1Auto.Case224.never },
  { table := BB6.Agent26F412F1Auto.Case225.p,
    sound := BB6.Agent26F412F1Auto.Case225.never },
  { table := BB6.Agent26F412F1Auto.Case226.p,
    sound := BB6.Agent26F412F1Auto.Case226.never },

  { table := BB6.Agent26F412F1TwoCounter.A.p,
    sound := BB6.Agent26F412F1TwoCounter.A.never },
  { table := BB6.Agent26F412F1TwoCounter.B.p,
    sound := BB6.Agent26F412F1TwoCounter.B.never },
  { table := BB6.Agent26F412F1AlternatingCounter.p,
    sound := BB6.Agent26F412F1AlternatingCounter.never },
  { table := BB6.Agent26F412F1Doubling.p,
    sound := BB6.Agent26F412F1Doubling.never },
  { table := BB6.Agent26F412F1BudgetCounter.p,
    sound := BB6.Agent26F412F1BudgetCounter.never },
  { table := BB6.Agent26F412F1BudgetBinary.p,
    sound := BB6.Agent26F412F1BudgetBinary.never }
]

/-- The exact 88 partial tables used by the parent-box graft. -/
def growthTables : List PartialMachine := growthLeaves.map GrowthLeaf.table

theorem growthLeaves_count : growthLeaves.length = 88 := by
  decide

theorem growthTables_count : growthTables.length = 88 := by
  simp [growthTables, growthLeaves_count]

/-- The 89th known F1 certificate is a finite weighted-bound leaf, not a
    universal nonhalting theorem. -/
def lateTable : PartialMachine := BB6.Agent26F412F1Late.p

/-- All 89 entries in the generator's known F1 certificate registry. -/
def allKnownTables : List PartialMachine := growthTables ++ [lateTable]

theorem allKnownTables_count : allKnownTables.length = 89 := by
  simp [allKnownTables, lateTable, growthTables_count]

/-- Every table in the manifest carries a universal nonhalting proof. -/
theorem growthTables_sound {p : PartialMachine} (hp : p ∈ growthTables)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  rcases List.mem_map.mp hp with ⟨leaf, hleaf, heq⟩
  have hm' : compatible leaf.table m := by simpa [heq] using hm
  exact leaf.sound m hm'

/-- The complete 89-entry known registry is sound at B ≥ 24908. The 88
    nonhalting leaves are converted to any weighted bound; the final leaf
    uses its direct finite-bound theorem. -/
theorem allKnownTables_sound (B : Nat) (hB : 24908 ≤ B)
    {p : PartialMachine} (hp : p ∈ allKnownTables)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases List.mem_append.mp hp with hgrowth | hlate
  · exact weighted_never B m (growthTables_sound hgrowth m hm)
  · simp only [List.mem_singleton] at hlate
    subst p
    exact BB6.Agent26F412F1Late.bound B hB m hm



def allTables : List PartialMachine :=
  allKnownTables ++ [BB6.Agent26F412F1TwinSweep.p false, BB6.Agent26F412F1TwinSweep.p true]

theorem allTables_sound (B : Nat) (hB : 24908 ≤ B)
    (p : PartialMachine) (hp : p ∈ allTables)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases List.mem_append.mp hp with h | h
  · exact allKnownTables_sound B hB h m hm
  · simp only [List.mem_cons,List.not_mem_nil,List.or_false] at h
    rcases h with h | h
    · subst p
      exact weighted_never B m (BB6.Agent26F412F1TwinSweep.never false m hm)
    · subst p
      exact weighted_never B m (BB6.Agent26F412F1TwinSweep.never true m hm)

#print axioms allTables_sound
end BB6.Agent26F412F1Registry

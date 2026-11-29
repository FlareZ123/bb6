import TM23LocalDeps
import BusyBeaver.Bridge
import BusyBeaver.BB6.NonHalt.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open BusyBeaver
open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31ThreeHole
open BB6.Agent41Raw139Small
open BB6.Agent41Raw139SmallPlus
open BB6.Agent41Raw139SmallPair
open BB6.Agent14Raw139Core
open BB6.Agent6Raw139Normalized
open BB6.Agent14Raw139NormalizedCertified19Finite
open BB6.Agent47WeightedHalt
open BB6.Agent8TNFPath

namespace BB6.Agent45TM23Raw139

/-- The upstream machine is pinned by the shared source-audit workflow. -/
def source : ConjectureMachines.Machine 6 2 :=
  BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.machine

def original : Machine := BB6.ConjectureBridge.toAgent8 source

theorem original_never : NeverHalts original :=
  BB6.ConjectureBridge.not_halts_to_agent8 source
    ((ConjectureMachines.isNotHalt_toBB_iff_not_halts source).mp
      (by simpa [source] using
        BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.is_not_halt))

def upstreamTable : PartialMachine := forgetHaltRows original

theorem upstreamTable_never :
    ∀ m, compatible upstreamTable m → NeverHalts m :=
  forgetHaltRows_all_completions_neverHalt original original_never

/-- The first-use path from the blank-root cylinder.  Times are the exact
    transition indices at which each previously-unassigned slot is first read. -/
def firstUsePath : List (Nat × Slot) :=
  [ (1, (1, false))
  , (2, (2, false))
  , (3, (3, true))
  , (4, (4, true))
  , (5, (5, false))
  , (7, (1, true))
  , (10, (2, true))
  , (15, (5, true))
  , (17, (3, false))
  , (18, (0, true))
  ]

theorem firstUsePath_checked :
    pathCheck original BB6.CoverageAdapter.firstOneCylinder 2 firstUsePath = true := by
  decide

theorem firstUsePath_is_authentic :
    FirstHolePath upstreamTable 6 :=
  checked_from_root original firstUsePath firstUsePath_checked

def b1 : Move := ⟨false, true, 1⟩
def c1 : Move := ⟨true, true, 1⟩
def f1 : Move := ⟨true, false, 2⟩
def zeroLA : Move := ⟨false, false, 0⟩

/-- This is the D1=0LE / E1=1LF row in the normalized Raw139 frontier. -/
def tm23Row : PartialMachine := BB6.Agent41Raw139Small.parent

/-- The next first-use edge fixes F0=1LA. -/
def f0Leaf : PartialMachine :=
  refine tm23Row (5, false) (some ⟨true, false, 0⟩)

theorem tm23Row_eq_normalized_leaf :
    sameTable tm23Row (BB6.Agent14Raw139Core.child 1 ⟨true, false, 5⟩) = true := by
  decide

theorem tm23Row_occurs_once_in_48 :
    (normalizedAfterSourceAcceptedNineteen.filter
      (fun p => sameTable p tm23Row)).length = 1 := by
  decide

theorem tm23Row_is_in_48 :
    tm23Row ∈ normalizedAfterSourceAcceptedNineteen := by
  decide

/-- After F0=1LA, the remaining first-use queries are B1,C1,F1,D0,A1.
    All nonselected ordinary children remain explicit residuals. -/
def only (selected : Move) (next : PartialAudit) : Move → PartialAudit :=
  fun mv => if mv = selected then next else .unresolved

def tm23TailAudit : PartialAudit :=
  .split 7 (1, true) (only b1
    (.split 10 (2, true) (only c1
      (.split 15 (5, true) (only f1
        (.split 17 (3, false) (only zeroLA
          (.split 18 (0, true) (only zeroLA .unresolved)))))))))

theorem f0Leaf_root :
    f0Leaf initialSlot = some (some ⟨true, true, 1⟩) := by
  decide

theorem f0Leaf_no_assigned_halt :
    weightedTNFNoAssignedHalt f0Leaf := by
  decide

theorem tm23TailAudit_valid :
    validate 512 f0Leaf tm23TailAudit = true := by
  decide

def tm23TailResiduals := remaining f0Leaf tm23TailAudit

def tm23Final : PartialMachine :=
  refine
    (refine
      (refine
        (refine
          (refine f0Leaf (1, true) (some b1))
          (2, true) (some c1))
        (5, true) (some f1))
      (3, false) (some zeroLA))
    (0, true) (some zeroLA)

theorem tm23Final_table_matches_upstream :
    tableOK tm23Final upstreamTable = true := by
  decide

theorem tm23Final_eq_upstream :
    tm23Final = upstreamTable :=
  tableOK_sound tm23Final upstreamTable tm23Final_table_matches_upstream

theorem tm23Final_has_one_hole :
    holeCount tm23Final = 1 := by
  decide

theorem tm23Final_occurs_once_in_tail :
    (tm23TailResiduals.filter
      (fun e => tableOK e.2 upstreamTable)).length = 1 := by
  decide

/-- Remove the source-certified one-hole TM23 cylinder from the explicit
    first-use residual list. -/
def tm23TailRemaining :=
  removeTable upstreamTable tm23TailResiduals

theorem tm23TailResiduals_count :
    tm23TailResiduals.length = 116 := by
  decide

theorem tm23TailRemaining_count :
    tm23TailRemaining.length = 115 := by
  decide

theorem tm23TailRemaining_mass :
    rawMass tm23TailRemaining = 233968075 := by
  decide

/-- The F0=1LA leaf is now partitioned through five more first-hole queries;
    its exact one-hole TM23 leaf is discharged by the pinned upstream theorem. -/
theorem tm23Tail_contract :
    ∀ m, compatible f0Leaf m →
      WeightedBound 512 m ∨
        ∃ e ∈ tm23TailRemaining, compatible e.2 m := by
  intro m hm
  exact removeTable_sound 512 upstreamTable upstreamTable_never
    tm23TailResiduals m
    (BB6.Agent41Raw139Small.sound 512 f0Leaf tm23TailAudit
      f0Leaf_root f0Leaf_no_assigned_halt tm23TailAudit_valid m hm)

def residualsAfterTM23 : List (List Move × PartialMachine) :=
  residualsPair.filter (fun e => !(tableOK e.2 f0Leaf)) ++
    tm23TailRemaining

theorem f0Leaf_occurs_once_in_residualsPair :
    (residualsPair.filter (fun e => tableOK e.2 f0Leaf)).length = 1 := by
  decide

theorem residualsAfterTM23_count :
    residualsAfterTM23.length = 192 := by
  decide

theorem residualsAfterTM23_mass :
    rawMass residualsAfterTM23 = 4783499400 := by
  decide

/-- The existing Raw139 pair contract is refined at its F0=1LA residual.
    The five additional first-hole splits plus the source theorem remove
    10,172,550 raw completions from this branch's prior residual frontier. -/
theorem parent_contract_after_tm23 :
    ∀ m, compatible tm23Row m →
      WeightedBound 512 m ∨
        ∃ e ∈ residualsAfterTM23, compatible e.2 m := by
  intro m hm
  rcases parent_contract_pair m hm with hbound | ⟨e, he, hcompat⟩
  · exact Or.inl hbound
  · by_cases hmatch : tableOK e.2 f0Leaf = true
    · have heq : e.2 = f0Leaf := tableOK_sound e.2 f0Leaf hmatch
      have hcompat' : compatible f0Leaf m := by
        rw [← heq]
        exact hcompat
      rcases tm23Tail_contract m hcompat' with hbound | ⟨e', he', hcompat''⟩
      · exact Or.inl hbound
      · exact Or.inr ⟨e', List.mem_append.mpr (Or.inr he'), hcompat''⟩
    · exact Or.inr
        ⟨e, List.mem_append.mpr
          (Or.inl (List.mem_filter.mpr ⟨he, by simp [hmatch]⟩)), hcompat⟩

theorem weightedBound_mono_local {A B : Nat} (hAB : A ≤ B)
    {m : Machine} (h : WeightedBound A m) : WeightedBound B m := by
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) hAB

/-- The 48-row normalized frontier with the D1=0LE/E1=1LF row replaced by
    the 192-row descendant complement after the TM23 source leaf. -/
def normalizedAfterTM23 : List PartialMachine :=
  (normalizedAfterSourceAcceptedNineteen.filter
    (fun p => !(sameTable p tm23Row))) ++
    residualsAfterTM23.map Prod.snd

def tableMass (ps : List PartialMachine) : Nat :=
  (ps.map fun p => 25 ^ holeCount p).sum

theorem normalizedAfterTM23_count :
    normalizedAfterTM23.length = 239 := by
  decide

theorem normalizedAfterTM23_mass_drop :
    tableMass normalizedAfterSourceAcceptedNineteen =
      tableMass normalizedAfterTM23 + 1320016225 := by
  decide

/-- Conditional replacement theorem for the current 48-row Raw139 interface.
    It keeps all 47 unaffected rows and every unresolved sibling explicit. -/
theorem normalizedAfterSourceAcceptedNineteen_cover_from_tm23
    (B : Nat) (hB : 512 ≤ B)
    (hfrontier : ∀ p ∈ normalizedAfterTM23, Cover (WeightedBound B) p) :
    ∀ p ∈ normalizedAfterSourceAcceptedNineteen,
      Cover (WeightedBound B) p := by
  intro p hp
  by_cases hmatch : sameTable p tm23Row = true
  · have heq : p = tm23Row := sameTable_sound hmatch
    subst p
    refine Cover.leaf tm23Row ?_
    intro m hm
    rcases parent_contract_after_tm23 m hm with hbound | ⟨e, he, hcompat⟩
    · exact weightedBound_mono_local hB hbound
    · have hmem : e.2 ∈ normalizedAfterTM23 := by
        apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      exact (hfrontier e.2 hmem).sound m hcompat
  · have hmem : p ∈ normalizedAfterTM23 := by
      apply List.mem_append.mpr
      left
      exact List.mem_filter.mpr ⟨hp, by simp [hmatch]⟩
    exact hfrontier p hmem

theorem remainingTables_cover_from_tm23
    (B : Nat) (hB : 512 ≤ B)
    (h19 : ∀ q ∈ sourceAcceptedNineteen, Cover (WeightedBound B) q)
    (hfrontier : ∀ p ∈ normalizedAfterTM23, Cover (WeightedBound B) p) :
    ∀ p ∈ remainingTables, Cover (WeightedBound B) p :=
  remainingTables_cover_from_48_certified B h19
    (normalizedAfterSourceAcceptedNineteen_cover_from_tm23 B hB hfrontier)

#print axioms original_never
#print axioms firstUsePath_is_authentic
#print axioms tm23TailAudit_valid
#print axioms tm23Tail_contract
#print axioms parent_contract_after_tm23
#print axioms normalizedAfterTM23_count
#print axioms normalizedAfterTM23_mass_drop
#print axioms normalizedAfterSourceAcceptedNineteen_cover_from_tm23
#print axioms remainingTables_cover_from_tm23

end BB6.Agent45TM23Raw139

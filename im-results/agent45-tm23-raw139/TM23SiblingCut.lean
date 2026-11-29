import Raw139SmallPair
import TM23SiblingGrowth

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent45TM23SiblingCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent41Raw139Small BB6.Agent41Raw139SmallPlus
open BB6.Agent41Raw139SmallPair

def row : PartialMachine := BB6.Agent41Raw139Small.parent
def f0Leaf : PartialMachine := refine row (5,false) (some ⟨true,false,0⟩)
def b1Leaf : PartialMachine := refine f0Leaf (1,true) (some ⟨false,true,1⟩)
def c1Leaf : PartialMachine := refine b1Leaf (2,true) (some ⟨true,true,1⟩)
def f1Leaf : PartialMachine := refine c1Leaf (5,true) (some ⟨true,false,2⟩)
def terminalParent : PartialMachine := refine f1Leaf (3,false) (some ⟨false,false,0⟩)
theorem f0Leaf_nohalt : weightedTNFNoAssignedHalt f0Leaf :=
  weightedTNFNoAssignedHalt_refine row (5,false) ⟨true,false,0⟩
    BB6.Agent41Raw139Small.parent_nohalt

theorem terminalParent_nohalt : weightedTNFNoAssignedHalt terminalParent :=
  weightedTNFNoAssignedHalt_refine f1Leaf (3,false) ⟨false,false,0⟩
    (weightedTNFNoAssignedHalt_refine c1Leaf (5,true) ⟨true,false,2⟩
      (weightedTNFNoAssignedHalt_refine b1Leaf (2,true) ⟨true,true,1⟩
        (weightedTNFNoAssignedHalt_refine f0Leaf (1,true) ⟨false,true,1⟩ f0Leaf_nohalt)))

def zeroLA : Move := ⟨false,false,0⟩
def tm23Final : PartialMachine := refine terminalParent (0,true) (some zeroLA)

/-- Every A1 sibling except TM23 is covered by one exact last-hole query,
    side-cycle certificate, or one of the two unbounded sweep proofs. -/
def terminalAudit : PartialAudit :=
  .split 18 (0,true) (pick [
  .unresolved,
  .closed (.last 22 (4,false)),
  .closed (.cycle 23 38 true (-5)),
  .closed (.last 70 (4,false)),
  .closed (.last 19 (4,false)),
  .closed (.last 25 (4,false)),
  .closed (.cycle 7 28 true (-2)),
  .closed (.cycle 7 14 true (-2)),
  .closed (.cycle 74 40 true (2)),
  .closed (.cycle 7 16 true (-2)),
  .closed (.last 19 (4,false)),
  .closed (.cycle 7 30 true (-2)),
  .closed (.cycle 20 18 true (-2)),
  .closed (.cycle 21 16 true (-1)),
  .closed (.cycle 23 16 true (-3)),
  .closed (.proven (BB6.Agent45TM23SiblingGrowth.table true) (BB6.Agent45TM23SiblingGrowth.never true)),
  .closed (.last 19 (4,false)),
  .closed (.proven (BB6.Agent45TM23SiblingGrowth.table false) (BB6.Agent45TM23SiblingGrowth.never false)),
  .closed (.cycle 7 28 true (-2)),
  .closed (.cycle 7 14 true (-2)),
  .closed (.last 21 (4,false)),
  .closed (.cycle 17 2 true (-2)),
  .closed (.last 19 (4,false)),
  .closed (.cycle 7 32 true (-2))
])

theorem terminal_valid : validate 512 terminalParent terminalAudit = true := by decide

theorem terminal_remaining :
    remaining terminalParent terminalAudit = [([zeroLA],tm23Final)] := by rfl

theorem terminal_contract :
    ∀ m, compatible terminalParent m →
      WeightedBound 512 m ∨ compatible tm23Final m := by
  intro m hm
  rcases BB6.Agent41Raw139Small.sound 512 terminalParent terminalAudit
    (by decide) terminalParent_nohalt terminal_valid m hm with h | ⟨e,he,hc⟩
  · exact Or.inl h
  · rw [terminal_remaining] at he
    have hEq : e = ([zeroLA],tm23Final) := List.mem_singleton.mp he
    subst e
    exact Or.inr hc

theorem terminal_cover (h : Cover (WeightedBound 512) tm23Final) :
    Cover (WeightedBound 512) terminalParent := by
  refine Cover.leaf terminalParent ?_
  intro m hm
  rcases terminal_contract m hm with hB | hc
  · exact hB
  · exact h.sound m hc

/-- At earlier first-use levels, close all independently witnessed side cycles. -/
def d0Audit : PartialAudit :=
  .split 17 (3,false) (pick [
  terminalAudit,
  .closed (.cycle 7 14 true (-2)),
  .closed (.cycle 7 14 true (-2)),
  .unresolved,
  .unresolved,
  .closed (.cycle 25 16 true (-3)),
  .unresolved,
  .closed (.cycle 7 12 true (-1)),
  .closed (.cycle 7 12 true (-1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 20 14 true (0)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 26 16 true (-2)),
  .unresolved,
  .closed (.cycle 7 12 true (-1)),
  .closed (.cycle 7 12 true (-1)),
  .unresolved,
  .unresolved,
  .closed (.cycle 7 14 true (-1))
])
def f1Audit : PartialAudit :=
  .split 15 (5,true) (pick [
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 8 8 true (0)),
  .closed (.cycle 9 8 true (1)),
  .unresolved,
  .closed (.cycle 4 12 true (-2)),
  .unresolved,
  .closed (.cycle 6 10 true (-2)),
  .closed (.cycle 8 10 true (0)),
  d0Audit,
  .unresolved,
  .unresolved,
  .closed (.cycle 7 12 true (-1)),
  .unresolved,
  .closed (.cycle 8 8 true (0)),
  .closed (.cycle 9 8 true (1)),
  .unresolved,
  .closed (.cycle 14 2 true (1)),
  .unresolved
])
def c1Audit : PartialAudit :=
  .split 10 (2,true) (pick [
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  f1Audit,
  .closed (.cycle 2 9 true (-2)),
  .unresolved,
  .unresolved,
  .unresolved
])
def tailAudit : PartialAudit :=
  .split 7 (1,true) (pick [
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 4 4 false (0)),
  .unresolved,
  .unresolved,
  c1Audit,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 4 4 false (0)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved
])

theorem tail_valid : validate 512 f0Leaf tailAudit = true := by decide

def tailRemaining := remaining f0Leaf tailAudit

theorem tail_remaining_count : tailRemaining.length = 71 := by decide

theorem tail_contract :
    ∀ m, compatible f0Leaf m →
      WeightedBound 512 m ∨ ∃ e ∈ tailRemaining, compatible e.2 m :=
  BB6.Agent41Raw139Small.sound 512 f0Leaf tailAudit
    (by decide) f0Leaf_nohalt tail_valid

/-- Source-authenticated refinement of the existing 78-cylinder Raw139 complement.
    Retains TM23 unconditionally; makes no use of its currently disputed upstream axiom audit. -/
def residualsAfterSiblingCut : List (List Move × PartialMachine) :=
  residualsPair.filter (fun e => !(tableOK e.2 f0Leaf)) ++ tailRemaining

theorem parent_contract :
    ∀ m, compatible row m →
      WeightedBound 512 m ∨ ∃ e ∈ residualsAfterSiblingCut, compatible e.2 m := by
  intro m hm
  rcases parent_contract_pair m hm with hbound | ⟨e,he,hcompat⟩
  · exact Or.inl hbound
  · by_cases hmatch : tableOK e.2 f0Leaf = true
    · have heq : e.2 = f0Leaf := tableOK_sound e.2 f0Leaf hmatch
      have hc : compatible f0Leaf m := by
        rw [← heq]
        exact hcompat
      rcases tail_contract m hc with hbound | ⟨e',he',hc'⟩
      · exact Or.inl hbound
      · exact Or.inr ⟨e',List.mem_append.mpr (Or.inr he'),hc'⟩
    · exact Or.inr ⟨e,List.mem_append.mpr (Or.inl
        (List.mem_filter.mpr ⟨he,by simp [hmatch]⟩)),hcompat⟩

#print axioms terminal_contract
#print axioms tail_contract
#print axioms parent_contract
#print axioms terminal_cover
#print axioms tail_remaining_count
end BB6.Agent45TM23SiblingCut

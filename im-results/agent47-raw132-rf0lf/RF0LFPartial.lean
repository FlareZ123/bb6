import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent47RF0LFPartial
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
def codes : List Nat := [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 24]
def parent : PartialMachine := FAR.fromCodes codes
theorem parent_support : TNFSupport parent 6 := by
  intro s t ht
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a
  all_goals first | (change none = some t at ht; contradiction) | (injection ht with h; subst t; constructor; decide; intro mv h; cases h; decide)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> decide
def tree (h0LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 0]) m → WeightedBound 1000 m) (h0LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 4]) m → WeightedBound 1000 m) (h0LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 8]) m → WeightedBound 1000 m) (h0LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 12]) m → WeightedBound 1000 m) (h0LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 16]) m → WeightedBound 1000 m) (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 2]) m → WeightedBound 1000 m) (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 6]) m → WeightedBound 1000 m) (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 10]) m → WeightedBound 1000 m) (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 14]) m → WeightedBound 1000 m) (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 18]) m → WeightedBound 1000 m) : Cut := .split 9 (5,true) (byCutMove [
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 0]) 1000 h0LA,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 4]) 1000 h0LB,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 8]) 1000 h0LC,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 12]) 1000 h0LD,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 16]) 1000 h0LE,
.closed (.cycle 11 1 false (-1)),
.closed (.cycle 0 10 true (0)),
.closed (.cycle 1 9 true (1)),
.closed (.cycle 22 1 false (4)),
.closed (.cycle 19 1 false (3)),
.closed (.cycle 16 1 false (2)),
.closed (.cycle 13 1 false (1)),
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 2]) 1000 h1LA,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 6]) 1000 h1LB,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 10]) 1000 h1LC,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 14]) 1000 h1LD,
.bounded (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 18]) 1000 h1LE,
.closed (.cycle 11 1 false (-1)),
.closed (.cycle 0 10 true (0)),
.closed (.cycle 1 9 true (1)),
.closed (.cycle 5 8 false (5)),
.closed (.cycle 6 6 false (4)),
.closed (.cycle 7 4 false (3)),
.closed (.cycle 8 2 false (2))])
theorem join
    (h0LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 0]) m → WeightedBound 1000 m)
    (h0LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 4]) m → WeightedBound 1000 m)
    (h0LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 8]) m → WeightedBound 1000 m)
    (h0LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 12]) m → WeightedBound 1000 m)
    (h0LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 16]) m → WeightedBound 1000 m)
    (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 2]) m → WeightedBound 1000 m)
    (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 6]) m → WeightedBound 1000 m)
    (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 10]) m → WeightedBound 1000 m)
    (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 14]) m → WeightedBound 1000 m)
    (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 20, 18]) m → WeightedBound 1000 m) : Cover (WeightedBound 1000) parent := by
  let tr := tree h0LA h0LB h0LC h0LD h0LE h1LA h1LB h1LC h1LD h1LE
  have checked : BB6.Agent32PackedCut.checkAt 1000 codes 6 0 startH tr = true := by rfl
  have cp := checkAt_sound 1000 codes 6 0 startH tr (by decide) rfl checked
  exact Cover.leaf _ (cover_of_checked 1000 parent 6 tr (by decide) parent_support parent_root parent_nohalt cp.1 cp.2)
#print axioms join
end BB6.Agent47RF0LFPartial

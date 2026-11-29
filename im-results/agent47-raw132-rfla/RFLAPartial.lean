import PackedCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent47RFLAPartial
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
def codes : List Nat := [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 2, 24]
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
def tree (h0LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h0LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 8, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h0LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 12, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h0LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 16, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h0LF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 20, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1LF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) (h1RF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) : Cut := .split 7 (1,true) (byCutMove [
.bounded (FAR.fromCodes [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h0LA,
.closed (.cycle 1 8 true (1)),
.bounded (FAR.fromCodes [7, 24, 11, 8, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h0LC,
.bounded (FAR.fromCodes [7, 24, 11, 12, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h0LD,
.bounded (FAR.fromCodes [7, 24, 11, 16, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h0LE,
.bounded (FAR.fromCodes [7, 24, 11, 20, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h0LF,
.closed (.cycle 0 8 true (0)),
.closed (.cycle 1 7 true (1)),
.closed (.cycle 2 6 true (2)),
.closed (.cycle 3 5 true (3)),
.closed (.cycle 4 4 true (4)),
.closed (.cycle 6 3 true (4)),
.bounded (FAR.fromCodes [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LA,
.bounded (FAR.fromCodes [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LB,
.bounded (FAR.fromCodes [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LC,
.bounded (FAR.fromCodes [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LD,
.bounded (FAR.fromCodes [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LE,
.bounded (FAR.fromCodes [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1LF,
.closed (.cycle 0 8 true (0)),
.closed (.cycle 1 7 true (1)),
.closed (.cycle 2 6 true (2)),
.closed (.cycle 3 5 true (3)),
.closed (.cycle 4 4 true (4)),
.bounded (FAR.fromCodes [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 2, 24]) 10000 h1RF])
theorem join
    (h0LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h0LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 8, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h0LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 12, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h0LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 16, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h0LF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 20, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LA : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LB : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LC : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LD : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LE : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1LF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m)
    (h1RF : ∀ m, compatible (FAR.fromCodes [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 2, 24]) m → WeightedBound 10000 m) : Cover (WeightedBound 10000) parent := by
  let tr := tree h0LA h0LC h0LD h0LE h0LF h1LA h1LB h1LC h1LD h1LE h1LF h1RF
  have checked : BB6.Agent32PackedCut.checkAt 10000 codes 6 0 startH tr = true := by rfl
  have cp := checkAt_sound 10000 codes 6 0 startH tr (by decide) rfl checked
  exact Cover.leaf _ (cover_of_checked 10000 parent 6 tr (by decide) parent_support parent_root parent_nohalt cp.1 cp.2)
#print axioms join
end BB6.Agent47RFLAPartial

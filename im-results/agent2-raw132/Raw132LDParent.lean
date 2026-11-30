import Raw132FirstCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨true,false,3⟩
def next (mv : Move) : PartialMachine := refine p (4,true) (some mv)

theorem p_support : TNFSupport p 5 := child_support ⟨true,false,3⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

/-- Exact first-hole split at primitive step 6, with 14 checked
    translated cycles and ten remaining canonical E1 children. -/
def kids : Move → Cut := byCutMove [
  FirstCut.ray 0 7 0, FirstCut.ray 1 6 1, FirstCut.ray 2 5 2, FirstCut.ray 3 4 3, .unresolved, .unresolved,
  FirstCut.ray 0 7 0, FirstCut.ray 1 6 1, FirstCut.ray 2 5 2, FirstCut.ray 3 4 3, FirstCut.ray 5 3 3, .unresolved,
  .unresolved, .unresolved, .unresolved, FirstCut.ray 5 2 3, .unresolved, .unresolved,
  FirstCut.ray 0 7 0, FirstCut.ray 1 6 1, FirstCut.ray 2 5 2, FirstCut.ray 3 4 3, .unresolved, .unresolved]

def tree : Cut := .split 6 (4,true) kids
theorem checked : check 1000 p 5 tree = true := by decide

def openMoves : List Move := [⟨true,false,0⟩, ⟨true,false,1⟩, ⟨true,false,2⟩, ⟨false,false,4⟩, ⟨true,false,4⟩, ⟨true,true,4⟩, ⟨false,false,5⟩, ⟨false,true,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem residuals_eq : residuals p 5 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 5 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 5 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

theorem eq_1LA : next ⟨true,false,0⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,2,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LB : next ⟨true,false,1⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,6,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LC : next ⟨true,false,2⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,10,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0LE : next ⟨false,false,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,16,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LE : next ⟨true,false,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,18,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1RE : next ⟨true,true,4⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,19,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0LF : next ⟨false,false,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,20,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_0RF : next ⟨false,true,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,21,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1LF : next ⟨true,false,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,22,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem eq_1RF : next ⟨true,true,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,24,14,23,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

/-- Typed literal interface consumed by the generated child Covers. -/
structure E1Covers (B : Nat) : Prop where
  c1LA : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,2,24,24])
  c1LB : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,6,24,24])
  c1LC : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,10,24,24])
  c0LE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,16,24,24])
  c1LE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,18,24,24])
  c1RE : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,19,24,24])
  c0LF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,20,24,24])
  c0RF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,21,24,24])
  c1LF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,22,24,24])
  c1RF : Cover (WeightedBound B) (FAR.fromCodes [7,24,11,24,13,24,17,24,14,23,24,24])

theorem cover_from_literal (B : Nat) (hB : 1000 ≤ B) (h : E1Covers B) :
    Cover (WeightedBound B) p := by
  apply cover_of_children B hB
  intro mv hmv
  simp [openMoves] at hmv
  rcases hmv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [eq_1LA]; exact h.c1LA
  · rw [eq_1LB]; exact h.c1LB
  · rw [eq_1LC]; exact h.c1LC
  · rw [eq_0LE]; exact h.c0LE
  · rw [eq_1LE]; exact h.c1LE
  · rw [eq_1RE]; exact h.c1RE
  · rw [eq_0LF]; exact h.c0LF
  · rw [eq_0RF]; exact h.c0RF
  · rw [eq_1LF]; exact h.c1LF
  · rw [eq_1RF]; exact h.c1RF

/-- The exact Raw132 parent interface after consuming the E0=1LD branch. -/
theorem root_cover (B : Nat) (hB : 1000 ≤ B)
    (hE : ∀ mv ∈ FirstCut.openMoves, mv ≠ ⟨true,false,3⟩ → Cover (WeightedBound B) (child mv))
    (hLD : E1Covers B) : Cover (WeightedBound B) parent := by
  apply FirstCut.cover_of_children B hB
  intro mv hmv
  by_cases heq : mv = ⟨true,false,3⟩
  · subst mv; exact cover_from_literal B hB hLD
  · exact hE mv hmv heq

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
#print axioms cover_from_literal
#print axioms root_cover

end BB6.Agent2Raw132LDParent

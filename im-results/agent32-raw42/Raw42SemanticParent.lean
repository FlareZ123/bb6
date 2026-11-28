import Raw42GlobalBridge
import Raw420LESemanticJoin
import Raw421LESemanticJoin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw42SemanticParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath

/-- All premises are exact semantic Covers for the original 10 already
    accepted first-query children and the 48 second-query refinements of
    0LE and 1LE. The implication uses no Cut certificate data. -/
theorem cover_literal_from_semantic
    (h0LA : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨false,false,0⟩))
    (h0RA : Cover (WeightedBound 1006) (BB6.Agent32Raw42.child ⟨false,true,0⟩))
    (h1LA : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,false,0⟩))
    (h1RA : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,true,0⟩))
    (h0RB : Cover (WeightedBound 1006) (BB6.Agent32Raw42.child ⟨false,true,1⟩))
    (h1LB : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,false,1⟩))
    (h1RB : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,true,1⟩))
    (h1LC : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,false,2⟩))
    (h0LE_00 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,0⟩)))
    (h0LE_01 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,1⟩)))
    (h0LE_02 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,2⟩)))
    (h0LE_03 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,3⟩)))
    (h0LE_04 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,4⟩)))
    (h0LE_05 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,false,5⟩)))
    (h0LE_06 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,0⟩)))
    (h0LE_07 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,1⟩)))
    (h0LE_08 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,2⟩)))
    (h0LE_09 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,3⟩)))
    (h0LE_10 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,4⟩)))
    (h0LE_11 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨false,true,5⟩)))
    (h0LE_12 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,0⟩)))
    (h0LE_13 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,1⟩)))
    (h0LE_14 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,2⟩)))
    (h0LE_15 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,3⟩)))
    (h0LE_16 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,4⟩)))
    (h0LE_17 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,false,5⟩)))
    (h0LE_18 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,0⟩)))
    (h0LE_19 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,1⟩)))
    (h0LE_20 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,2⟩)))
    (h0LE_21 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,3⟩)))
    (h0LE_22 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,4⟩)))
    (h0LE_23 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨false,false,4⟩) (4,false) (some ⟨true,true,5⟩)))
    (h0RE : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨false,true,4⟩))
    (h1LE_00 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,0⟩)))
    (h1LE_01 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,1⟩)))
    (h1LE_02 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,2⟩)))
    (h1LE_03 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,3⟩)))
    (h1LE_04 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,4⟩)))
    (h1LE_05 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,false,5⟩)))
    (h1LE_06 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,0⟩)))
    (h1LE_07 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,1⟩)))
    (h1LE_08 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,2⟩)))
    (h1LE_09 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,3⟩)))
    (h1LE_10 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,4⟩)))
    (h1LE_11 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨false,true,5⟩)))
    (h1LE_12 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,0⟩)))
    (h1LE_13 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,1⟩)))
    (h1LE_14 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,2⟩)))
    (h1LE_15 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,3⟩)))
    (h1LE_16 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,4⟩)))
    (h1LE_17 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,false,5⟩)))
    (h1LE_18 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,0⟩)))
    (h1LE_19 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,1⟩)))
    (h1LE_20 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,2⟩)))
    (h1LE_21 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,3⟩)))
    (h1LE_22 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,4⟩)))
    (h1LE_23 : Cover (WeightedBound 100006) (refine (BB6.Agent32Raw42.child ⟨true,false,4⟩) (4,false) (some ⟨true,true,5⟩)))
    (h1RE : Cover (WeightedBound 100006) (BB6.Agent32Raw42.child ⟨true,true,4⟩))
    : Cover (WeightedBound 100006) BB6.Agent17Raw42GlobalBridge.literal := by
  rw [← BB6.Agent17Raw42GlobalBridge.parent_eq_literal]
  exact BB6.Agent32Raw42NamedJoin.cover_from_named 100006 (by decide)
    h0LA
    (BB6.Agent32Raw42NamedJoin.lift_cover (by decide) h0RA)
    h1LA
    h1RA
    (BB6.Agent32Raw42NamedJoin.lift_cover (by decide) h0RB)
    h1LB
    h1RB
    h1LC
    (BB6.Agent32Raw420LE.Semantic.cover_from_named h0LE_00 h0LE_01 h0LE_02 h0LE_03 h0LE_04 h0LE_05 h0LE_06 h0LE_07 h0LE_08 h0LE_09 h0LE_10 h0LE_11 h0LE_12 h0LE_13 h0LE_14 h0LE_15 h0LE_16 h0LE_17 h0LE_18 h0LE_19 h0LE_20 h0LE_21 h0LE_22 h0LE_23)
    h0RE
    (BB6.Agent32Raw421LE.Semantic.cover_from_named h1LE_00 h1LE_01 h1LE_02 h1LE_03 h1LE_04 h1LE_05 h1LE_06 h1LE_07 h1LE_08 h1LE_09 h1LE_10 h1LE_11 h1LE_12 h1LE_13 h1LE_14 h1LE_15 h1LE_16 h1LE_17 h1LE_18 h1LE_19 h1LE_20 h1LE_21 h1LE_22 h1LE_23)
    h1RE
#print axioms cover_literal_from_semantic
end BB6.Agent32Raw42SemanticParent

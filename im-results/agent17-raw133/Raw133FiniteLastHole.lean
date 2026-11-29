import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Agent17 finite Raw133 residual: F0=1LF@6, F1=1RA@9,
A1=0LB@10, B1=0LA@11, C1=1RD@263, E1 queried@1333.
This is one last-hole leaf, not the complete six-hole parent Cover. -/

namespace BB6.Agent17Raw133FiniteLastHole
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit

def empty : PartialMachine := fun _ => none
def parent0 := refine empty (0,false) (some ⟨true,true,1⟩)  -- A0=1RB
def parent1 := refine parent0 (1,false) (some ⟨true,true,2⟩) -- B0=1RC
def parent2 := refine parent1 (2,false) (some ⟨false,true,3⟩) -- C0=0RD
def parent3 := refine parent2 (3,false) (some ⟨true,false,4⟩) -- D0=1LE
def parent4 := refine parent3 (3,true) (some ⟨false,true,5⟩) -- D1=0RF
def parent : PartialMachine := refine parent4 (4,false) (some ⟨false,true,3⟩) -- E0=0RD

theorem empty_nohalt : weightedTNFNoAssignedHalt empty := by
  intro s
  simp [empty]

theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  weightedTNFNoAssignedHalt_refine parent4 (4,false) ⟨false,true,3⟩
    (weightedTNFNoAssignedHalt_refine parent3 (3,true) ⟨false,true,5⟩
      (weightedTNFNoAssignedHalt_refine parent2 (3,false) ⟨true,false,4⟩
        (weightedTNFNoAssignedHalt_refine parent1 (2,false) ⟨false,true,3⟩
          (weightedTNFNoAssignedHalt_refine parent0 (1,false) ⟨true,true,2⟩
            (weightedTNFNoAssignedHalt_refine empty (0,false) ⟨true,true,1⟩
              empty_nohalt))))))

def afterF0 := refine parent (5,false) (some ⟨true,false,5⟩)
def afterF1 := refine afterF0 (5,true) (some ⟨true,true,0⟩)
def afterA1 := refine afterF1 (0,true) (some ⟨false,false,1⟩)
def afterB1 := refine afterA1 (1,true) (some ⟨false,false,0⟩)
def finiteTable := refine afterB1 (2,true) (some ⟨true,true,3⟩)

theorem finite_root :
    finiteTable initialSlot = some (some ⟨true,true,1⟩) := by
  decide

theorem finite_nohalt : weightedTNFNoAssignedHalt finiteTable := by
  change weightedTNFNoAssignedHalt (refine afterB1 (2,true) (some ⟨true,true,3⟩))
  apply weightedTNFNoAssignedHalt_refine
  change weightedTNFNoAssignedHalt (refine afterA1 (1,true) (some ⟨false,false,0⟩))
  apply weightedTNFNoAssignedHalt_refine
  change weightedTNFNoAssignedHalt (refine afterF1 (0,true) (some ⟨false,false,1⟩))
  apply weightedTNFNoAssignedHalt_refine
  change weightedTNFNoAssignedHalt (refine afterF0 (5,true) (some ⟨true,true,0⟩))
  apply weightedTNFNoAssignedHalt_refine
  change weightedTNFNoAssignedHalt (refine parent (5,false) (some ⟨true,false,5⟩))
  apply weightedTNFNoAssignedHalt_refine
  exact parent_nohalt

theorem path_queries :
    zipQueryOK 3000 parent 6 (5,false) = true ∧
    zipQueryOK 3000 afterF0 9 (5,true) = true ∧
    zipQueryOK 3000 afterF1 10 (0,true) = true ∧
    zipQueryOK 3000 afterA1 11 (1,true) = true ∧
    zipQueryOK 3000 afterB1 263 (2,true) = true ∧
    zipQueryOK 3000 finiteTable 1333 (4,true) = true := by decide +kernel

theorem last_leaf_check :
    zipCheck 3000 finiteTable (.last 1333 (4,true)) = true := by decide +kernel

noncomputable def certificate : WeightedTNFCertificate 3000 finiteTable 6 :=
  certifiedZip 3000 finiteTable (.last 1333 (4,true))
    finite_root finite_nohalt last_leaf_check

theorem weighted (m : Machine) (hm : compatible finiteTable m) :
    WeightedBound 3000 m := certificate.sound m hm

theorem cover : Cover (WeightedBound 3000) finiteTable := certificate.toCover

#print axioms path_queries
#print axioms last_leaf_check
#print axioms weighted
#print axioms cover
end BB6.Agent17Raw133FiniteLastHole

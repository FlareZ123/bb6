import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Agent17 finite Raw133 residual: F0=1LF@6, F1=1RA@9,
A1=0LB@10, B1=0LA@11, C1=1RD@263, E1 queried@1333.
This is one last-hole leaf, not the complete six-hole parent Cover. -/

namespace BB6.Agent17Raw133FiniteLastHole
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit

def parent : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | _,_ => none

def afterF0 := refine parent (5,false) (some ⟨true,false,5⟩)
def afterF1 := refine afterF0 (5,true) (some ⟨true,true,0⟩)
def afterA1 := refine afterF1 (0,true) (some ⟨false,false,1⟩)
def afterB1 := refine afterA1 (1,true) (some ⟨false,false,0⟩)
def finiteTable := refine afterB1 (2,true) (some ⟨true,true,3⟩)

theorem finite_root :
    finiteTable initialSlot = some (some ⟨true,true,1⟩) := by
  decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,b⟩
  have hq : q.val < 6 := q.isLt
  by_cases h0 : q.val = 0
  · have hq0 : q = 0 := Fin.ext h0
    subst q
    cases b <;> simp [parent]
  · by_cases h1 : q.val = 1
    · have hq1 : q = 1 := Fin.ext h1
      subst q
      cases b <;> simp [parent]
    · by_cases h2 : q.val = 2
      · have hq2 : q = 2 := Fin.ext h2
        subst q
        cases b <;> simp [parent]
      · by_cases h3 : q.val = 3
        · have hq3 : q = 3 := Fin.ext h3
          subst q
          cases b <;> simp [parent]
        · by_cases h4 : q.val = 4
          · have hq4 : q = 4 := Fin.ext h4
            subst q
            cases b <;> simp [parent]
          · by_cases h5 : q.val = 5
            · have hq5 : q = 5 := Fin.ext h5
              subst q
              cases b <;> simp [parent]
            · omega

theorem finite_nohalt : weightedTNFNoAssignedHalt finiteTable :=
  weightedTNFNoAssignedHalt_refine afterB1 (2,true) ⟨true,true,3⟩
    (weightedTNFNoAssignedHalt_refine afterA1 (1,true) ⟨false,false,0⟩
      (weightedTNFNoAssignedHalt_refine afterF1 (0,true) ⟨false,false,1⟩
        (weightedTNFNoAssignedHalt_refine afterF0 (5,true) ⟨true,true,0⟩
          (weightedTNFNoAssignedHalt_refine parent (5,false) ⟨true,false,5⟩
            parent_nohalt))))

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
